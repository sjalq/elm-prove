'use strict';

// File, terminal and process transport. Test selection, payloads, verdicts,
// expected diagnostics and the exit status come from the Elm driver.
const fs = require('node:fs');
const { spawn, spawnSync } = require('node:child_process');
const posix = process.platform !== 'win32';

// Each command has a private process group, including npm's compiler
// descendants. Keep the timer until all inherited output pipes close.
function stop(child) {
  if (!child.pid) return;
  if (posix) {
    try {
      process.kill(-child.pid, 'SIGKILL');
    } catch (error) {
      if (error.code !== 'ESRCH') throw error;
    }
  } else {
    const tree = spawnSync('taskkill.exe', ['/pid', String(child.pid), '/t', '/f']);
    if (tree.status !== 0) child.kill('SIGKILL');
  }
}

function execute({ cwd, command, args, env, inherit, input, timeout, maxBuffer, supervise }, owner) {
  return new Promise(resolve => {
    const child = spawn(command, args, {
      cwd, detached: posix,
      stdio: supervise ? ['pipe', 'pipe', 'pipe', 'ipc'] : 'pipe',
      env: inherit ? { ...process.env, ...env } : env,
    });
    const nested = new AbortController();
    let ioError = null;
    let pending = Promise.resolve();

    const cancel = reason => {
      if (nested.signal.aborted) return;
      ioError = reason;
      nested.abort();
      stop(child);
    };
    const abort = () => cancel('ECANCELED');
    owner?.addEventListener('abort', abort, { once: true });
    const timer = setTimeout(() => cancel('ETIMEDOUT'), timeout);
    function capture(stream) {
      const chunks = [];
      let bytes = 0;
      stream.on('data', chunk => {
        bytes += chunk.length;
        if (bytes > maxBuffer) cancel('ERR_CHILD_PROCESS_STDIO_MAXBUFFER');
        else chunks.push(chunk);
      });
      return () => Buffer.concat(chunks).toString('utf8');
    }
    const stdout = capture(child.stdout);
    const stderr = capture(child.stderr);

    // Elm issues one operation at a time. Run its nested commands here
    // so they remain supervised if the requesting job is interrupted.
    if (supervise) child.on('message', commands => {
      if (nested.signal.aborted) return;
      pending = Promise.all(commands.map(cmd => execute(cmd, nested.signal)))
        .then(outcomes => {
          if (child.connected) child.send(outcomes, err => { if (err) cancel(err.code); });
        }, err => cancel(err.code ?? err.message));
    });
    child.once('error', err => { ioError ??= err.code; });
    child.once('close', async (status, signal) => {
      clearTimeout(timer);
      owner?.removeEventListener('abort', abort);
      nested.abort();
      await pending;
      resolve({ status, signal, error: ioError, stdout: stdout(), stderr: stderr() });
    });
    child.stdin.on('error', err => { ioError ??= err.code; });
    child.stdin.end(input);
  });
}

const operations = {
  read: r => fs.readFileSync(r.path, 'utf8'),
  write: r => fs.writeFileSync(r.path, r.text),
  append: r => fs.appendFileSync(r.path, Buffer.from(r.bytes)),
  list: r => fs.readdirSync(r.path),
  copy: r => fs.cpSync(r.path, r.to, { recursive: true }),
  mkdir: r => fs.mkdirSync(r.path, { recursive: true }),
  temp: r => fs.mkdtempSync(r.path),
  unlink: r => fs.rmSync(r.path, { force: true }),
  real: r => fs.realpathSync(r.path),
  stat: r => {
    const s = fs.lstatSync(r.path);
    return { mode: s.mode, link: s.isSymbolicLink(), file: s.isFile(), directory: s.isDirectory() };
  },
  link: r => fs.linkSync(r.path, r.to),
  symlink: r => fs.symlinkSync(r.path, r.to, r.type),
  chmod: r => fs.chmodSync(r.path, r.mode),
  umask: r => process.umask(r.mode),
  stdout: r => process.stdout.write(r.text),
  stderr: r => process.stderr.write(r.text),
};

function drive(file, name, flags, ready) {
  const { Elm } = require(file);
  if (ready) fs.writeSync(2, ready);
  const app = Elm[name].init({ flags });
  if (app.ports.done) {
    app.ports.done.subscribe(value => process.stdout.write(JSON.stringify(value)));
    return;
  }
  process.exitCode = 1;
  const reply = value => app.ports.input.send({ value: value ?? null });
  const failure = error => app.ports.input.send({ error: error.message });
  app.ports.output.subscribe(r => {
    if (r.op === 'exit') {
      process.exitCode = r.status;
      return;
    }
    try {
      if (r.op === 'exec') {
        if (process.send) {
          process.once('message', reply);
          process.send(r.commands);
        } else {
          Promise.all(r.commands.map(cmd => execute(cmd))).then(reply, failure);
        }
      } else if (r.op === 'worker') {
        const worker = require(r.path).Elm.Prover.Main.init();
        const timer = setTimeout(() => failure(new Error('Worker response timeout')), r.timeout);
        worker.ports.response.subscribe(value => {
          clearTimeout(timer);
          // Let Elm finish dispatching before the driver starts another worker.
          queueMicrotask(() => reply(value));
        });
        try {
          worker.ports.request.send(r.request);
        } catch (error) {
          clearTimeout(timer);
          failure(error);
        }
      } else {
        reply(operations[r.op](r));
      }
    } catch (error) {
      failure(error);
    }
  });
}

module.exports = { drive };
if (require.main === module) {
  const { file, name, flags, ready } = JSON.parse(fs.readFileSync(0, 'utf8'));
  drive(file, name, flags, ready);
}
