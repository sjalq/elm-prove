#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const TESTS_DIR = __dirname;
const outFile = path.join(os.tmpdir(), `elm-prove-tests-${process.pid}.js`);

try {
  const compile = spawnSync('elm', ['make', 'TestMain.elm', `--output=${outFile}`], {
    cwd: TESTS_DIR,
    encoding: 'utf8',
  });
  if (compile.status !== 0) {
    process.stderr.write(compile.stdout || '');
    process.stderr.write(compile.stderr || '');
    process.exit(1);
  }

  const { Elm } = require(outFile);
  const app = Elm.TestMain.init({ flags: 20261227 });
  app.ports.done.subscribe((report) => {
    const passed = (report.results || []).filter((r) => r.passed).length;
    const total = (report.results || []).length;
    console.log(`Elm tests: ${report.ok ? 'PASS' : 'FAIL'} (${passed}/${total} passed, 100 fuzz runs/property)`);
    for (const r of report.results || []) {
      console.log(`  ${r.passed ? '[OK]  ' : '[FAIL]'} ${r.label}`);
      if (!r.passed && r.failure) {
        console.log(`          ${r.failure}`);
      }
    }
    if (report.error) {
      console.error(`  [ERROR] ${report.error}`);
    }
    if (fs.existsSync(outFile)) fs.unlinkSync(outFile);
    process.exitCode = report.ok ? 0 : 1;
  });
} catch (err) {
  if (fs.existsSync(outFile)) fs.unlinkSync(outFile);
  console.error(err);
  process.exit(1);
}
