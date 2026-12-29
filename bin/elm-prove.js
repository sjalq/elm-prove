#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const root = path.resolve(__dirname, '..');
const { Elm } = require(path.join(root, 'dist', 'elm-prove.js'));

const files = {
  resolve: file => path.resolve(file),
  list: dir => fs.readdirSync(dir),
  read: file => fs.readFileSync(file, 'latin1'),
  stat(file) {
    const real = fs.realpathSync(file);
    const stat = fs.statSync(real, { bigint: true });
    return {
      real, relative: path.relative(process.cwd(), real),
      file: stat.isFile(), directory: stat.isDirectory(),
      device: String(stat.dev), inode: String(stat.ino), mode: Number(stat.mode),
    };
  },
  writable(file) {
    fs.accessSync(file, fs.constants.W_OK);
    return null;
  },
  publish(file, { text, mode }) {
    const dir = fs.mkdtempSync(path.join(path.dirname(file), '.elm-prove-'));
    try {
      const staged = path.join(dir, 'bundle.json');
      fs.writeFileSync(staged, text, { mode, flag: 'wx' });
      fs.renameSync(staged, file);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
    return null;
  },
};

const app = Elm.Prover.Cli.init({ flags: { args: process.argv.slice(2), root } });
process.exitCode = 1;
app.ports.output.subscribe(({ op, path: file, payload, status, text }) => {
  if (op === 'exit') {
    process.stdout.write(text);
    process.exitCode = status;
    return;
  }
  let reply;
  try {
    reply = { value: files[op](file, payload) };
  } catch (err) {
    reply = { error: { code: err.code || '', message: err.message } };
  }
  app.ports.input.send(reply);
});
