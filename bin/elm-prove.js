#!/usr/bin/env node
'use strict';

const fs = require('fs');
const path = require('path');

const ROOT = path.resolve(__dirname, '..');
const BUNDLE_PATH = path.join(ROOT, 'dist', 'elm-prove.js');

function usage() {
  console.log(`elm-prove — Zero-syntax theorem prover for Elm

Usage:
  elm-prove check [dir-or-file ...] [--spec] [--certificate=<out.json>] [--json]
  elm-prove self-check [--certificate=<out.json>] [--json]
  elm-prove replay <bundle.json> [--spec] [--json]
`);
}

function walkElmFiles(targetPath) {
  const resolved = path.resolve(targetPath);
  if (!fs.existsSync(resolved)) {
    throw new Error(`Path not found: ${targetPath}`);
  }
  const stat = fs.statSync(resolved);
  if (stat.isFile()) {
    return resolved.endsWith('.elm') ? [resolved] : [];
  }
  const results = [];
  const skip = new Set(['elm-stuff', 'node_modules', '.git', 'dist', 'tests']);
  function recurse(dir) {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      if (skip.has(entry.name)) continue;
      const full = path.join(dir, entry.name);
      if (entry.isDirectory()) {
        recurse(full);
      } else if (entry.isFile() && entry.name.endsWith('.elm')) {
        results.push(full);
      }
    }
  }
  recurse(resolved);
  results.sort();
  return results;
}

function readSourceFiles(paths) {
  const seen = new Set();
  const files = [];
  for (const p of paths) {
    const abs = path.resolve(p);
    if (seen.has(abs)) continue;
    seen.add(abs);
    files.push({
      path: path.relative(process.cwd(), abs) || abs,
      content: fs.readFileSync(abs, 'utf8'),
    });
  }
  return files;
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
  lines.push(`${title}: ${report.ok ? 'PASS' : 'FAIL'} (${passed}/${total} verified${specCount > 0 ? `, ${specCount} Spec.Theorem` : ''})`);
  for (const r of report.results) {
    const icon = r.passed ? '  [OK]  ' : '  [FAIL]';
    const meta = r.passed
      ? `(${r.nodeCount} nodes${r.specVerified ? `, ${r.specStepCount} spec steps` : ''})`
      : '';
    lines.push(`${icon} ${r.moduleName}.${r.name} [${r.kind}] ${meta}`);
    if (!r.passed) {
      if (r.goal) lines.push(`          goal: ${r.goal}`);
      for (const msgLine of String(r.message).split('\n')) {
        lines.push(`          ${msgLine}`);
      }
    }
  }
  for (const err of report.errors || []) {
    lines.push(`  [ERROR] ${err}`);
  }
  return lines.join('\n');
}

async function main() {
  const rawArgs = process.argv.slice(2);
  if (rawArgs.length === 0 || rawArgs.includes('--help') || rawArgs.includes('-h')) {
    usage();
    process.exit(0);
  }

  const command = rawArgs[0];
  let requireSpec = false;
  let asJson = false;
  let certOut = null;
  const positional = [];

  for (let i = 1; i < rawArgs.length; i++) {
    const arg = rawArgs[i];
    if (arg === '--spec') {
      requireSpec = true;
    } else if (arg === '--json') {
      asJson = true;
    } else if (arg.startsWith('--certificate=')) {
      certOut = arg.slice('--certificate='.length);
    } else if (arg === '--certificate' && i + 1 < rawArgs.length) {
      certOut = rawArgs[++i];
    } else {
      positional.push(arg);
    }
  }

  let payload;
  let title;
  let filesForBundle = [];

  if (command === 'check') {
    const targets = positional.length > 0 ? positional : [process.cwd()];
    const filePaths = targets.flatMap(walkElmFiles);
    const files = readSourceFiles(filePaths);
    filesForBundle = files;
    payload = {
      command: 'check',
      requireSpec,
      includeCertificates: Boolean(certOut),
      files,
    };
    title = 'elm-prove check';
  } else if (command === 'self-check') {
    const selfPaths = [
      path.join(ROOT, 'src', 'Prover', 'Elm.elm'),
      path.join(ROOT, 'src', 'Prover', 'Spec.elm'),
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
    if (positional.length === 0) {
      console.error('Missing certificate bundle path. Usage: elm-prove replay <bundle.json>');
      process.exit(1);
    }
    const bundle = JSON.parse(fs.readFileSync(path.resolve(positional[0]), 'utf8'));
    payload = {
      command: 'replay',
      requireSpec,
      files: bundle.files || [],
      certificates: bundle.certificates || [],
    };
    title = 'elm-prove replay';
  } else {
    console.error(`Unknown command: ${command}`);
    usage();
    process.exit(1);
  }

  const report = await runWorker(payload);

  if (certOut) {
    const certs = (report.results || [])
      .filter((r) => r.passed && r.certificate)
      .map((r) => ({
        name: `${r.moduleName}.${r.name}`,
        certificate: r.certificate,
      }));
    const bundle = {
      files: filesForBundle,
      certificates: certs,
    };
    fs.writeFileSync(path.resolve(certOut), JSON.stringify(bundle, null, 2));
  }

  if (asJson) {
    process.stdout.write(JSON.stringify(report, null, 2) + '\n');
  } else {
    process.stdout.write(formatReport(title, report) + '\n');
  }

  process.exitCode = report.ok ? 0 : 1;
}

main().catch((err) => {
  console.error(err.message || err);
  process.exit(1);
});
