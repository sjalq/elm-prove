#!/usr/bin/env node
'use strict';

// The only build needed before the Elm driver can request its own processes.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const { drive } = require('./worker');

const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'elm-prove-tests-'));
process.on('exit', () => fs.rmSync(scratch, { recursive: true, force: true }));
const work = fs.realpathSync(scratch);
const driver = path.join(work, 'runner.js');
const build = spawnSync('elm', ['make', 'Runner.elm', '--optimize', '--output=' + driver], {
  cwd: __dirname, encoding: 'utf8', timeout: 60000, killSignal: 'SIGKILL',
});
if (build.error) throw build.error;
if (build.status !== 0) {
  process.stderr.write(build.stdout + build.stderr);
  process.exitCode = build.status ?? 1;
} else {
  drive(driver, 'Runner', {
    driver, work, scratch, root: path.resolve(__dirname, '..'), tests: __dirname,
    node: process.execPath, bin: path.dirname(process.execPath), args: process.argv.slice(2),
    child: false,
  });
}
