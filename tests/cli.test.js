'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const ROOT = path.resolve(__dirname, '..');
const BIN = path.join(ROOT, 'bin', 'elm-prove.js');
const BUNDLE = path.join(ROOT, 'dist', 'elm-prove.js');

function runCli(args, cwd = ROOT) {
  const res = spawnSync(process.execPath, [BIN, ...args], {
    cwd,
    encoding: 'utf8',
  });
  return {
    status: res.status,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function runWorker(payload) {
  const { Elm } = require(BUNDLE);
  return new Promise((resolve) => {
    const app = Elm.Prover.Main.init();
    app.ports.response.subscribe(resolve);
    app.ports.request.send(payload);
  });
}

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'elm-prove-test-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('elm-prove self-check passes all theorems with opaque Spec.Theorem', () => {
  const res = runCli(['self-check', '--json']);
  assert.equal(res.status, 0, res.stdout + res.stderr);
  const report = JSON.parse(res.stdout);
  assert.equal(report.ok, true);
  assert.ok(report.results.length >= 45, `expected >= 45 self-check proofs, got ${report.results.length}`);
  assert.ok(report.results.every((r) => r.passed && r.specVerified));
  assert.ok(report.results.some((r) => r.moduleName === 'CheckProof' && r.name === 'reduceSound'));
  assert.ok(report.results.some((r) => r.moduleName === 'CheckProof' && r.name === 'acceptSound'));
});

test('examples/stack verifies with --spec and replays exported JSON certificates', () => {
  withTempDir((tmp) => {
    const certPath = path.join(tmp, 'stack-certs.json');
    const checkRes = runCli(['check', 'examples/stack', '--spec', `--certificate=${certPath}`, '--json']);
    assert.equal(checkRes.status, 0, checkRes.stdout + checkRes.stderr);
    const checkReport = JSON.parse(checkRes.stdout);
    assert.equal(checkReport.ok, true);
    assert.equal(checkReport.results.length, 5);
    assert.ok(checkReport.results.every((r) => r.passed && r.specVerified));

    const replayRes = runCli(['replay', certPath, '--spec', '--json']);
    assert.equal(replayRes.status, 0, replayRes.stdout + replayRes.stderr);
    const replayReport = JSON.parse(replayRes.stdout);
    assert.equal(replayReport.ok, true);
    assert.equal(replayReport.results.length, 5);
    assert.ok(replayReport.results.every((r) => r.passed && r.specVerified));
  });
});

test('examples/ledger verifies MITI terminal invariants and requires contract with --spec', () => {
  const res = runCli(['check', 'examples/ledger', '--spec', '--json']);
  assert.equal(res.status, 0, res.stdout + res.stderr);
  const report = JSON.parse(res.stdout);
  assert.equal(report.ok, true);
  assert.equal(report.results.length, 5);
  assert.ok(report.results.some((r) => r.kind === 'requires' && r.passed && r.specVerified));
});

test('examples/merge verifies non-structural terminatesBy measures with --spec', () => {
  const res = runCli(['check', 'examples/merge', '--spec', '--json']);
  assert.equal(res.status, 0, res.stdout + res.stderr);
  const report = JSON.parse(res.stdout);
  assert.equal(report.ok, true);
  assert.equal(report.results.length, 6);
  const measures = report.results.filter((r) => r.kind === 'measure');
  assert.equal(measures.length, 2);
  assert.ok(measures.every((m) => m.passed && m.specVerified));
});

test('adversarial: rejects false claims (closed and open)', () => {
  withTempDir((tmp) => {
    fs.writeFileSync(
      path.join(tmp, 'FalseClaims.elm'),
      `module FalseClaims exposing (..)
import Proof exposing (Proof, auto, claim, equal, omega)

falseClosed : Proof
falseClosed =
    claim (equal 0 1) auto

falseOpen : Int -> Proof
falseOpen x =
    claim (equal (x + 1) x) omega
`
    );
    const res = runCli(['check', tmp, '--json']);
    assert.equal(res.status, 1);
    const report = JSON.parse(res.stdout);
    assert.equal(report.ok, false);
    assert.ok(report.results.every((r) => !r.passed));
  });
});

test('adversarial: endless loop cannot prove 0 == 1 or bypass CBV, while False && loop 0 evaluates to False', () => {
  withTempDir((tmp) => {
    fs.writeFileSync(
      path.join(tmp, 'Loop.elm'),
      `module Loop exposing (loop)

loop : Int -> Int
loop x =
    1 + loop x
`
    );
    fs.writeFileSync(
      path.join(tmp, 'LoopProof.elm'),
      `module LoopProof exposing (..)
import Loop
import Proof exposing (Proof, auto, claim, equal, evaluates, refl)

badDiscardsLoop : Proof
badDiscardsLoop =
    claim (equal ((\\x -> 0) (Loop.loop 0)) 0) refl

badLoopContradiction : Proof
badLoopContradiction =
    claim (equal 0 1) auto

okShortCircuitEval : Proof
okShortCircuitEval =
    claim (evaluates (False && (Loop.loop 0 == 0)) False) refl
`
    );
    const res = runCli(['check', tmp, '--json']);
    assert.equal(res.status, 1);
    const report = JSON.parse(res.stdout);
    assert.equal(report.ok, false);
    const byName = Object.fromEntries(report.results.map((r) => [r.name, r]));
    assert.equal(byName.badDiscardsLoop.passed, false);
    assert.equal(byName.badLoopContradiction.passed, false);
    assert.equal(byName.okShortCircuitEval.passed, true);
  });
});

test('adversarial: rejects growing recursion measure and circular/non-decreasing proofs', () => {
  withTempDir((tmp) => {
    fs.writeFileSync(
      path.join(tmp, 'Grow.elm'),
      `module Grow exposing (grow)

grow : Int -> Int
grow n =
    if n < 0 then
        0
    else
        grow (n + 1)
`
    );
    fs.writeFileSync(
      path.join(tmp, 'BadProofs.elm'),
      `module BadProofs exposing (..)
import Grow
import Proof exposing (Proof, claim, equal, terminatesBy, use)

badMeasure : Int -> Proof
badMeasure n =
    terminatesBy (Grow.grow n) n

circA : Proof
circA =
    claim (equal 0 1) (use circB)

circB : Proof
circB =
    claim (equal 0 1) (use circA)

selfLoop : List Int -> Proof
selfLoop xs =
    case xs of
        [] ->
            claim (equal 0 1) (use (selfLoop xs))

        h :: t ->
            claim (equal 0 1) (use (selfLoop (h :: t)))
`
    );
    const res = runCli(['check', tmp, '--json']);
    assert.equal(res.status, 1);
    const report = JSON.parse(res.stdout);
    assert.equal(report.ok, false);
    assert.ok(report.results.every((r) => !r.passed));
  });
});

test('adversarial: rejects broken requires precondition at unguarded call site', () => {
  withTempDir((tmp) => {
    fs.writeFileSync(
      path.join(tmp, 'UnsafeLedger.elm'),
      `module UnsafeLedger exposing (Status(..), isQueued, start, unsafeCaller)

type Status
    = Queued
    | Running
    | Finished

isQueued : Status -> Bool
isQueued st =
    case st of
        Queued -> True
        _ -> False

start : Status -> Status
start _ =
    Running

unsafeCaller : Status -> Status
unsafeCaller st =
    start st
`
    );
    fs.writeFileSync(
      path.join(tmp, 'UnsafeLedgerProof.elm'),
      `module UnsafeLedgerProof exposing (..)
import Proof exposing (Proof, requires)
import UnsafeLedger exposing (Status)

startNeedsQueued : Status -> Proof
startNeedsQueued st =
    requires (UnsafeLedger.isQueued st) (UnsafeLedger.start st)
`
    );
    const res = runCli(['check', tmp, '--json']);
    assert.equal(res.status, 1);
    const report = JSON.parse(res.stdout);
    assert.equal(report.ok, false);
    assert.ok(report.results.some((r) => r.kind === 'requires' && !r.passed && r.message.includes('UnsafeLedger.unsafeCaller')));
  });
});

test('adversarial: rejects Proof.todo hole', () => {
  withTempDir((tmp) => {
    fs.writeFileSync(
      path.join(tmp, 'TodoProof.elm'),
      `module TodoProof exposing (..)
import Proof exposing (Proof, claim, equal, todo)

openHole : Int -> Proof
openHole n =
    claim (equal n n) todo
`
    );
    const res = runCli(['check', tmp, '--json']);
    assert.equal(res.status, 1);
    const report = JSON.parse(res.stdout);
    assert.equal(report.ok, false);
    assert.match(report.results[0].message, /Proof\.todo/);
  });
});

test('adversarial: replay rejects tampered, forged, and forward-referencing JSON certificates', () => {
  withTempDir((tmp) => {
    const certPath = path.join(tmp, 'certs.json');
    const checkRes = runCli(['check', 'examples/stack', `--certificate=${certPath}`]);
    assert.equal(checkRes.status, 0);
    const orig = JSON.parse(fs.readFileSync(certPath, 'utf8'));

    // 1. Forge goal to 0 == 1
    const forgedGoal = structuredClone(orig);
    forgedGoal.certificates[0].certificate.goal = {
      tag: 'FEq',
      a: { tag: 'EInt', n: 0 },
      b: { tag: 'EInt', n: 1 },
    };
    const p1 = path.join(tmp, 'forged-goal.json');
    fs.writeFileSync(p1, JSON.stringify(forgedGoal));
    assert.equal(runCli(['replay', p1]).status, 1);

    // 2. Forward reference node (NSym 99)
    const forwardRef = structuredClone(orig);
    forwardRef.certificates[0].certificate.nodes = [{ tag: 'NSym', i: 99 }];
    const p2 = path.join(tmp, 'forward-ref.json');
    fs.writeFileSync(p2, JSON.stringify(forwardRef));
    assert.equal(runCli(['replay', p2]).status, 1);

    // 3. Open assumption left undischarged
    const openHyp = structuredClone(orig);
    openHyp.certificates[0].certificate.goal = { tag: 'FFalse' };
    openHyp.certificates[0].certificate.nodes = [{ tag: 'NAssume', p: { tag: 'FFalse' } }];
    const p3 = path.join(tmp, 'open-hyp.json');
    fs.writeFileSync(p3, JSON.stringify(openHyp));
    assert.equal(runCli(['replay', p3]).status, 1);
  });
});

test('mutation sensitivity: self-check rejects broken Check.reduce, Check.accept, and Check.checkNode', async () => {
  const selfFiles = [
    'src/Prover/Elm.elm',
    'src/Prover/Spec.elm',
    'src/Prover/Check.elm',
    'proofs/ElmProof.elm',
    'proofs/CheckProof.elm',
  ].map((rel) => ({
    path: rel,
    content: fs.readFileSync(path.join(ROOT, rel), 'utf8'),
  }));

  // Mutation A: corrupt Check.reduce base case (`expr` -> `EInt 0`)
  const mutA = selfFiles.map((f) =>
    f.path === 'src/Prover/Check.elm'
      ? { ...f, content: f.content.replace('if fuel <= 0 then\n        expr', 'if fuel <= 0 then\n        EInt 0') }
      : f
  );
  assert.notEqual(mutA[2].content, selfFiles[2].content);
  const resA = await runWorker({ command: 'self-check', files: mutA });
  assert.equal(resA.ok, false, 'Mutation A (corrupt Check.reduce) must fail self-check');

  // Mutation B: corrupt Check.accept to always return True
  const mutB = selfFiles.map((f) =>
    f.path === 'src/Prover/Check.elm'
      ? { ...f, content: f.content.replace('if cert.goal /= goal then\n        False', 'if cert.goal /= goal then\n        True') }
      : f
  );
  assert.notEqual(mutB[2].content, selfFiles[2].content);
  const resB = await runWorker({ command: 'self-check', files: mutB });
  assert.equal(resB.ok, false, 'Mutation B (corrupt Check.accept) must fail self-check');

  // Mutation C: corrupt Check.checkNode NCompute to drop `fuelL >= 0` guard
  const mutC = selfFiles.map((f) =>
    f.path === 'src/Prover/Check.elm'
      ? {
          ...f,
          content: f.content.replace(
            'if fuelL >= 0 && fuelR >= 0 && reduce fuelL prog lhs == reduce fuelR prog rhs then',
            'if reduce fuelL prog lhs == reduce fuelR prog rhs then'
          ),
        }
      : f
  );
  assert.notEqual(mutC[2].content, selfFiles[2].content);
  const resC = await runWorker({ command: 'self-check', files: mutC });
  assert.equal(resC.ok, false, 'Mutation C (drop NCompute fuel guard) must fail self-check');
});
