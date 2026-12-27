#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const TESTS_DIR = __dirname;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'elm-prove-tests-'));
const outFile = path.join(dir, 'tests.js');

try {
  const compile = spawnSync('elm', ['make', 'TestMain.elm', `--output=${outFile}`], {
    cwd: TESTS_DIR,
    encoding: 'utf8',
  });
  if (compile.status !== 0) {
    process.stderr.write(compile.stdout || '');
    process.stderr.write(compile.stderr || '');
    throw new Error('Elm test compilation failed');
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
    process.exitCode = report.ok ? 0 : 1;
  });
} catch (err) {
  console.error(err);
  process.exitCode = 1;
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
