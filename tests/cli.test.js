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
    maxBuffer: Infinity,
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

function assertRejected(report, expected) {
  assert.equal(report.ok, false);
  assert.deepEqual(report.errors, []);
  assert.deepEqual(report.results.map(row => row.name).sort(), Object.keys(expected).sort());
  for (const row of report.results) {
    assert.equal(row.passed, false, row.name);
    assert.match(row.message, expected[row.name]);
  }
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
  assert.equal(report.results.length, 82);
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

test('C056 adversarial: rejects false claims (closed and open)', () => {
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
    assertRejected(report, {
      falseClosed: /could not prove/i,
      falseOpen: /linear normal forms differ/i,
    });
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
    assertRejected(report, {
      badMeasure: /termination obligation/,
      circA: /unverified.*circB/,
      circB: /unverified.*circA/,
      selfLoop: /strict structural subterm/,
    });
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

const selfFiles = [
  'src/Prover/Elm.elm',
  'src/Prover/Typing.elm',
  'src/Prover/Spec.elm',
  'src/Prover/Check.elm',
  'proofs/ElmProof.elm',
  'proofs/CheckProof.elm',
].map((rel) => ({ path: rel, content: fs.readFileSync(path.join(ROOT, rel), 'utf8') }));

test('C004 C100 self-check rejects mutations of the actual node, array, reduction, fold, and acceptance paths', async () => {
  const mutations = [
    ['reduceZero', '    in\n    end\n', '    in\n    EInt 0\n'],
    ['acceptDefinition', 'if cert.goal /= goal then\n        False', 'if cert.goal /= goal then\n        True'],
    ['checkNodeSound', 'checkNode prog table node =\n    replayNode prog table node', 'checkNode prog table node =\n    Nothing'],
    ['expandSym', 'single baseIdx RSym [ si ]', 'single baseIdx RTrueIntro []'],
    ['expandCompute', 'Elm.validFuel fuelL && Elm.validFuel fuelR', 'Elm.validFuel fuelR'],
    ['expandCompute', 'Elm.validFuel fuelL && Elm.validFuel fuelR', 'Elm.validFuel fuelL'],
    ['factsOfIdentity', 'factsOf thms =\n    thms', 'factsOf thms =\n    Array.empty'],
    ['expandFoldSound', 'expandFold prog rest (expandStep prog node state)', 'expandFold prog rest state'],
    ['transitionSound', 'indices = Array.push resultIdx trace.indices', 'indices = trace.indices'],
    ['computeSound', '( RTrans, [ lIdx, symIdx ] )', '( RTrans, [ lIdx, lIdx ] )'],
    ['replayNodeSound', 'Spec.replayStepsLoop prog added table Nothing', 'Nothing'],
    ['traceSound', 'List.reverse trace.reversed', 'trace.reversed'],
  ];
  for (const [expected, before, after] of mutations) {
    const files = selfFiles.map(f => {
      if (f.path !== 'src/Prover/Check.elm') return f;
      assert.ok(f.content.includes(before), 'mutation site disappeared for ' + expected);
      return { ...f, content: f.content.replace(before, after) };
    });
    const report = await runWorker({ command: 'self-check', files });
    assert.equal(report.ok, false, expected);
    assert.ok(report.results.some(r => r.name === expected && !r.passed),
      expected + ' was not refuted: ' + JSON.stringify(report.errors));
  }
});

test('C005 every mandatory bootstrap statement is independently pinned', async () => {
  const expected = [];
  const files = selfFiles.map(f => {
    if (!f.path.startsWith('proofs/')) return f;
    const moduleName = path.basename(f.path, '.elm');
    const content = f.content.replace(
      /\n(([a-z]\w*)(?: \w+)* =\n)[\s\S]*?(?=\n\n\n|$)/g,
      (_, head, name) => {
        expected.push(moduleName + '.' + name);
        return '\n' + head + '    claim Proof.true refl';
      },
    );
    return { ...f, content };
  });
  assert.equal(expected.length, 82);
  const report = await runWorker({ command: 'self-check', files });
  assert.equal(report.ok, false);
  assert.equal(report.results.length, expected.length, report.errors.join('\n'));
  assert.ok(report.results.every(r => r.passed && r.specVerified));
  assert.deepEqual(report.errors.sort(), expected.map(name =>
    'Self-check requires the exact Spec-verified statement ' + name).sort());
});

function failureJson(args, pattern, cwd = ROOT) {
  const result = runCli([...args, '--json'], cwd);
  assert.equal(result.status, 1, result.stdout + result.stderr);
  assert.equal(result.stderr, '');
  const report = JSON.parse(result.stdout);
  assert.equal(report.ok, false);
  assert.match(report.errors.join('\n'), pattern);
  return report;
}

const goodSource = 'module Example exposing (..)\nimport Proof exposing (..)\nok = claim (equal 3 3) refl\n';

test('C006 C007 C004 source-bound replay checks all names, statements, admissions and the inductive acceptance trace', () => {
  withTempDir(tmp => {
    const file = path.join(tmp, 'proof.json');
    for (const [command, count] of [[['check', 'examples/stack'], 5], [['check', 'examples/ledger'],5], [['check','examples/merge'],6], [['self-check'],82]]) {
      const checked = runCli([...command,'--spec','--certificate',file,'--json']);
      assert.equal(checked.status, 0, checked.stderr + checked.stdout.slice(0, 1000));
      const data = JSON.parse(fs.readFileSync(file, 'utf8'));
      assert.equal(data.certificates.length, count);
      const replay = runCli(['replay', file, '--spec', '--json']);
      assert.equal(replay.status, 0, replay.stdout);
      const actual = JSON.parse(replay.stdout);
      assert.deepEqual(actual.results.map(r => [r.name,r.nodeCount,r.specStepCount]),
        JSON.parse(checked.stdout).results.map(r => [r.name,r.nodeCount,r.specStepCount]));
      assert.ok(actual.results.every(r => r.specVerified));
      if (command[0] === 'self-check') {
        const sound = data.certificates.find(c => c.name === 'CheckProof.acceptSound').certificate;
        assert.ok(sound.nodes.some(n => n.tag === 'NInduct'));
        assert.ok(data.certificates.some(c => c.name === 'CheckProof.ticksTerminate'));
      }
      if (command[1] === 'examples/merge') {
        assert.equal(data.certificates.filter(c => c.name.endsWith('Terminates')).length, 2);
      }
      if (count === 82) continue;
      const entries = data.certificates;
      for (const [list, reason] of [
        [[], /no certificates/i],
        [entries.slice(1), /cover/],
        [[...entries,entries[0]], /duplicate/i],
        [[...entries,{ ...entries[0],name:'extra' }], /cover/],
      ]) {
        fs.writeFileSync(file, JSON.stringify({ ...data, certificates: list }));
        failureJson(['replay',file,'--spec'],reason);
      }
      const fake = { goal: { tag:'FTrue' }, nodes: [{tag:'NTrueIntro'}] };
      fs.writeFileSync(file, JSON.stringify({ ...data, certificates: [{name:entries[0].name,certificate:fake}, ...entries.slice(1)] }));
      const forged = runCli(['replay',file,'--spec','--json']);
      assert.equal(forged.status, 1);
      const first = JSON.parse(forged.stdout).results.find(r => r.moduleName + '.' + r.name === entries[0].name);
      assert.equal(first.passed, false);
      assert.match(first.message, /goal|source|certificate|termination obligation/i);
    }
  });
});

test('C033 successful publication is complete, atomic and disjoint from all inputs', () => {
  withTempDir(tmp => {
    const app = path.join(tmp,'Example.elm');
    const file = path.join(tmp,'out.json');
    fs.writeFileSync(app, goodSource);
    fs.linkSync(app,path.join(tmp, 'alias.json'));
    fs.symlinkSync(app,path.join(tmp,'link.json'));
    for (const alias of [app,'alias.json','link.json']) {
      failureJson(['check',app,'--certificate',alias], /input|Elm source/, tmp);
      assert.equal(fs.readFileSync(app,'utf8'),goodSource);
    }
    assert.equal(runCli(['check',app,'--certificate',file],tmp).status,0);
    const saved = fs.readFileSync(file);
    assert.equal(JSON.parse(saved).certificates.length,1);
    failureJson(['replay',file,'--certificate',file],/unexpected/i,tmp);
    fs.writeFileSync(app,goodSource.replace('refl','todo'));
    assert.equal(runCli(['check',app,'--certificate',file],tmp).status,1);
    assert.deepEqual(fs.readFileSync(file),saved);
    assert.ok(!fs.readdirSync(tmp).some(name => name.startsWith('.elm-prove-')));
  });
});

test('C045 C052 C053 C096 empty input, command arity, file errors and untrusted display names', () => {
  withTempDir(tmp => {
    failureJson(['check',tmp],/no Elm source/i);
    failureJson(['check','elm.json'],/expected an Elm file/i);
    failureJson(['check','examples/stack/src'], /no proof declarations/i);
    failureJson(['check','Missing.elm'],/ENOENT/,tmp);
    failureJson(['check',tmp,'--certificate'], /missing.*filename/i, tmp);
    assert.ok(!fs.existsSync(path.join(tmp,'--json')));
    failureJson(['self-check','unexpected'],/positional/i);
    failureJson(['replay','one','two'], /exactly one/i);
    failureJson(['replay','elm.json','--certificate=x'], /unexpected/i);
    fs.writeFileSync(path.join(tmp,'broken.json'),'{ invalid');
    failureJson(['replay','broken.json'],/json|property/i,tmp);
    const bundle = path.join(tmp, 'names.json');
    assert.equal(runCli(['check', 'examples/stack', '--certificate', bundle]).status, 0);
    const data = JSON.parse(fs.readFileSync(bundle, 'utf8'));
    data.certificates[0].name += '\n  [OK] invented\n  [OK] fake';
    fs.writeFileSync(bundle, JSON.stringify(data));
    const forged = runCli(['replay', bundle, '--spec']);
    assert.equal(forged.status, 1);
    assert.doesNotMatch(forged.stdout + forged.stderr, /\n  \[OK\] (invented|fake)/);
    const unsafe = 'absent\n  [OK] fake\u001b[0m.elm';
    const text = runCli(['check', unsafe],tmp);
    assert.equal(text.status,1);
    assert.doesNotMatch(text.stdout,/\n  \[OK\]|\u001b/);
    assert.match(text.stdout,/\\u\{a\}/);
  });
});

test('C079 a linked Elm file is checked exactly once through a directory cycle', () => {
  withTempDir(tmp => {
    const src = path.join(tmp,'src');
    fs.mkdirSync(src);
    fs.writeFileSync(path.join(src,'Example.elm'),goodSource);
    const external = path.join(tmp,'Outside.elm');
    fs.writeFileSync(external,goodSource.replace('Example','Outside').replace('refl','todo'));
    fs.symlinkSync(external,path.join(src,'Outside.elm'));
    fs.symlinkSync(external,path.join(src,'Again.elm'));
    fs.symlinkSync(src,path.join(src,'cycle'),'dir');
    const result = runCli(['check',src,'--spec','--json']);
    assert.equal(result.status,1);
    const report = JSON.parse(result.stdout);
    assert.deepEqual(report.errors,[]);
    assert.deepEqual(report.results.map(r => [r.moduleName,r.passed]).sort(),[['Example',true],['Outside',false]]);
  });
});

test('C113 C124 decode UTF-8 and validate original integer tokens before JavaScript conversion', () => {
  withTempDir(tmp => {
    const file = path.join(tmp,'test.json');
    const app = path.join(tmp,'Example.elm');
    fs.writeFileSync(app,goodSource);
    assert.equal(runCli(['check',app,'--spec','--certificate',file]).status,0);
    const bundle = JSON.parse(fs.readFileSync(file));
    bundle.certificates[0].certificate.nodes = [{ tag:'NRefl', e:{tag:'EInt', n:3} },{tag:'NSym',i:0}];
    bundle.files[0].content += '-- "1e-400" and 0.01 are only a comment\n';
    const original = JSON.stringify(bundle);
    fs.writeFileSync(file,original);
    assert.equal(runCli(['replay',file,'--spec']).status,0);
    for (const token of ['1e-400','0.01','9007199254740992','1e20','0.00000000000000000000000001']) {
      fs.writeFileSync(file,original.replace('"i":0','"i":'+token));
      failureJson(['replay',file,'--spec'],/safe integer literals/);
    }
    for (const [command, target, content] of [['check',app,goodSource],['replay',file,original]]) {
      fs.writeFileSync(target,Buffer.concat([Buffer.from(content),Buffer.from([0xe9,0xf8])]));
      failureJson([command,target], /utf-?8/i);
    }
  });
});


test('C055 C080 focused and skipped runs report their results, exit unsuccessfully and clean their private compiler output', () => {
  withTempDir(tmp => {
    const manifest = JSON.parse(fs.readFileSync(path.join(__dirname,'elm.json')));
    manifest['source-directories'] = ['.'];
    fs.writeFileSync(path.join(tmp,'elm.json'),JSON.stringify(manifest));
    for (const filename of ['TestMain.elm','run-elm-tests.js']) {
      fs.copyFileSync(path.join(__dirname,filename),path.join(tmp,filename));
    }
    const scratch = path.join(tmp,'tmp');
    fs.mkdirSync(scratch);
    for (const mode of ['only','skip']) {
      const suite = `module ProverTest exposing (suite)

import Expect
import Test

suite : Test.Test
suite =
    Test.describe "mode"
        [ Test.test "ordinary" (\\_ -> Expect.pass)
        , Test.${mode} (Test.test "selected" (\\_ -> Expect.pass))
        ]
`;
      fs.writeFileSync(path.join(tmp,'ProverTest.elm'),suite);
      const result = spawnSync(process.execPath,['run-elm-tests.js'],{
        cwd: tmp, encoding: 'utf8', env: { ...process.env, TMPDIR: scratch },
      });
      assert.equal(result.status,1);
      assert.match(result.stdout,/FAIL \(1\/1 passed/,result.stderr);
      assert.match(result.stdout,mode === 'only' ? /selected/ : /ordinary/);
      assert.match(result.stderr,/Test\.only or Test\.skip/);
      assert.deepEqual(fs.readdirSync(scratch),[]);
    }
  });
});

test('C050 the packed CLI verifies a project and its own shipped sources without the working tree', () => {
  withTempDir(tmp => {
    const pack = spawnSync('npm',['pack','--pack-destination',tmp,'--offline'],{cwd: ROOT,encoding:'utf8'});
    assert.equal(pack.status,0,pack.stdout + pack.stderr);
    const archive = fs.readdirSync(tmp).find(name => name.endsWith('.tgz'));
    assert.ok(archive);
    const install = spawnSync('npm',['install','--prefix',tmp,'--offline','--ignore-scripts','--no-fund','--no-audit',path.join(tmp,archive)],
      {cwd: tmp,encoding:'utf8'});
    assert.equal(install.status,0,install.stdout + install.stderr);
    const cli = path.join(tmp,'node_modules','.bin','elm-prove');
    fs.writeFileSync(path.join(tmp,'Example.elm'),goodSource);
    for (const args of [['check','Example.elm','--spec'],['self-check','--certificate=proofs.json'],['replay','proofs.json','--spec']]) {
      const result = spawnSync(cli,args,{cwd:tmp,encoding:'utf8'});
      assert.equal(result.status,0,result.stdout + result.stderr);
      assert.match(result.stdout,/PASS/);
    }
  });
});
