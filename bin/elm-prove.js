#!/usr/bin/env node
'use strict';

const fs = require('fs');
const path = require('path');

const ROOT = path.resolve(__dirname, '..');
const BUNDLE_PATH = path.join(ROOT, 'dist', 'elm-prove.js');

function usage() {
  console.log(`elm-prove, Zero-syntax theorem prover for Elm

Usage:
  elm-prove check [dir-or-file ...] [--spec] [--certificate=<out.json>] [--json]
  elm-prove self-check [--certificate=<out.json>] [--json]
  elm-prove replay <bundle.json> [--spec] [--json]
`);
}

function readText(file) {
  return new TextDecoder('utf-8', { fatal: true }).decode(fs.readFileSync(file));
}

function readBundle(file) {
  const source = readText(file);
  // All numeric fields in this format are exact integer tokens. Check them
  // before JSON.parse can round, underflow, or turn an exponent into Infinity.
  const tokens = /"(?:[^"\\]|\\.)*"|-?\d+(?:\.\d+)?(?:[Ee][+-]?\d+)?/gu;
  for (const [token] of source.matchAll(tokens)) {
    if (!token.startsWith('"') && (!/^-?\d+$/.test(token) || !Number.isSafeInteger(Number(token)))) {
      throw new Error('Certificate numbers must be safe integer literals');
    }
  }
  return JSON.parse(source);
}

function readSourceFiles(targets) {
  const directories = new Set();
  const paths = new Set();
  const skip = new Set(['elm-stuff', 'node_modules', '.git', 'dist', 'tests']);
  function visit(file, explicit) {
    const real = fs.realpathSync(file);
    const stat = fs.statSync(real);
    if (stat.isDirectory()) {
      if (directories.has(real)) return;
      directories.add(real);
      for (const name of fs.readdirSync(real).sort()) {
        if (!skip.has(name)) visit(path.join(real, name), false);
      }
    } else if (stat.isFile() && file.endsWith('.elm')) {
      paths.add(real);
    } else if (explicit) {
      throw new Error('Expected an Elm file or directory at ' + file);
    }
  }
  for (const target of targets) visit(path.resolve(target), true);
  if (!paths.size) throw new Error('No Elm source files found');
  return Array.from(paths, file => ({
    path: path.relative(process.cwd(), file),
    content: readText(file),
  }));
}

function publishBundle(output, files, results) {
  const destination = path.resolve(output);
  if (destination.endsWith('.elm')) throw new Error('Refusing to replace Elm source ' + output);
  if (fs.existsSync(destination)) {
    const stat = fs.statSync(destination);
    if (!stat.isFile() || files.some(file => {
      const input = fs.statSync(file.path);
      return input.dev === stat.dev && input.ino === stat.ino;
    })) throw new Error('Certificate output aliases an input or is not a file');
  }
  const certificates = [];
  for (const result of results) {
    if (result.kind === 'registration') continue;
    if (!result.passed || !result.certificate) throw new Error('Incomplete certificate export');
    certificates.push({
      name: result.moduleName + '.' + result.name,
      certificate: result.certificate,
    });
  }
  if (!certificates.length) throw new Error('No proof certificates to export');
  const dir = fs.mkdtempSync(path.join(path.dirname(destination), '.elm-prove-'));
  try {
    const staged = path.join(dir, 'bundle.json');
    fs.writeFileSync(staged, JSON.stringify({ files, certificates }) + '\n', { flag: 'wx' });
    fs.renameSync(staged, destination);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function printable(value) {
  return String(value).replace(/[\p{Cc}\p{Cf}\p{Zl}\p{Zp}]/gu, ch =>
    '\\u{' + ch.codePointAt(0).toString(16) + '}');
}

function runWorker(payload) {
  if (!fs.existsSync(BUNDLE_PATH)) {
    throw new Error(`Compiled Elm worker not found at ${BUNDLE_PATH}. Run \`npm run build\` first.`);
  }
  const { Elm } = require(BUNDLE_PATH);
  return new Promise((resolve, reject) => {
    const app = Elm.Prover.Main.init();
    let settled = false;
    app.ports.response.subscribe((reply) => {
      if (settled) return;
      settled = true;
      resolve(reply);
    });
    try {
      app.ports.request.send(payload);
    } catch (err) {
      if (!settled) {
        settled = true;
        reject(err);
      }
    }
  });
}

function formatReport(title, report) {
  const lines = [];
  const passed = report.results.filter((r) => r.passed).length;
  const total = report.results.length;
  const specCount = report.results.filter((r) => r.specVerified).length;
  const registrations = report.results.filter((r) => r.kind === 'registration').length;
  lines.push(`${title}: ${report.ok ? 'PASS' : 'FAIL'} (${passed - registrations}/${total - registrations} verified${registrations ? ", " + registrations + " registered" : ""}${specCount > 0 ? `, ${specCount} Spec.Theorem` : ''})`);
  for (const r of report.results) {
    const icon = r.passed ? '  [OK]  ' : '  [FAIL]';
    const meta = r.passed
      ? `(${r.nodeCount} nodes${r.specVerified ? `, ${r.specStepCount} spec steps` : ''})`
      : '';
    lines.push(`${icon} ${printable(r.moduleName)}.${printable(r.name)} [${printable(r.kind)}] ${meta}`);
    if (!r.passed) {
      if (r.goal) lines.push(`          goal: ${printable(r.goal)}`);
      lines.push('          ' + printable(r.message));
    }
  }
  for (const err of report.errors || []) {
    lines.push(`  [ERROR] ${printable(err)}`);
  }
  return lines.join('\n');
}

const rawArgs = process.argv.slice(2);
const asJson = rawArgs.includes('--json');

function reportResult(title, report) {
  const text = asJson ? JSON.stringify(report, null, 2) : formatReport(title, report);
  process.stdout.write(text + '\n');
  process.exitCode = report.ok ? 0 : 1;
}

async function main() {
  if (!rawArgs.length || ['-h', '--help'].includes(rawArgs[0])) return usage();
  const command = rawArgs[0];
  let requireSpec = false;
  let certOut = null;
  const positional = [];
  for (let i = 1; i < rawArgs.length; i++) {
    const arg = rawArgs[i];
    if (arg === '--spec') {
      requireSpec = true;
    } else if (arg === '--json') {
      continue;
    } else if (arg === '--certificate' || arg.startsWith('--certificate=')) {
      if (certOut || command === 'replay') throw new Error('Unexpected --certificate');
      certOut = arg === '--certificate' ? rawArgs[++i] : arg.slice('--certificate='.length);
      if (!certOut || certOut.startsWith('-')) throw new Error('Missing --certificate filename');
    } else if (arg.startsWith('-')) {
      throw new Error('Unknown option ' + arg);
    } else {
      positional.push(arg);
    }
  }

  let payload;
  let title;
  let filesForBundle = [];

  if (command === 'check') {
    const targets = positional.length > 0 ? positional : [process.cwd()];
    const files = readSourceFiles(targets);
    filesForBundle = files;
    payload = {
      command: 'check',
      requireSpec,
      includeCertificates: Boolean(certOut),
      files,
    };
    title = 'elm-prove check';
  } else if (command === 'self-check') {
    if (positional.length) throw new Error('self-check takes no positional arguments');
    const selfPaths = [
      path.join(ROOT, 'src', 'Prover', 'Elm.elm'),
      path.join(ROOT, 'src', 'Prover', 'Spec.elm'),
      path.join(ROOT, 'src', 'Prover', 'Typing.elm'),
      path.join(ROOT, 'src', 'Prover', 'Check.elm'),
      path.join(ROOT, 'proofs', 'ElmProof.elm'),
      path.join(ROOT, 'proofs', 'CheckProof.elm'),
    ];
    const files = readSourceFiles(selfPaths);
    filesForBundle = files;
    payload = {
      command: 'self-check',
      includeCertificates: Boolean(certOut),
      files,
    };
    title = 'elm-prove self-check';
  } else if (command === 'replay') {
    if (positional.length !== 1) throw new Error('replay requires exactly one certificate bundle');
    const bundle = readBundle(positional[0]);
    payload = {
      command: 'replay',
      requireSpec,
      files: bundle.files || [],
      certificates: bundle.certificates || [],
    };
    title = 'elm-prove replay';
  } else {
    throw new Error('Unknown command ' + command);
  }

  const report = await runWorker(payload);
  if (certOut && report.ok) publishBundle(certOut, filesForBundle, report.results);
  reportResult(title, report);
}

main().catch(err => reportResult('elm-prove', {
  ok: false, results: [], errors: [String(err.message || err)],
}));
