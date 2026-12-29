# `elm-prove`: Defect Root-Cause Analysis and Preventative Tooling Recommendations

> **Audience:** Another engineering or architecture agent analyzing `elm-prove` to harden its architecture, design preventative CI/dev tooling, or evaluate structural simplifications.
>
> **Empirical basis:** 5 consecutive fresh, read-only critique rounds by `gpt-6.3-astra` against baseline commit `06172a3` (initial implementation, 27 files, ~15.1k LOC), yielding **125 distinct verified defects** (**51 HIGH, 65 MEDIUM, 9 LOW**), followed by one cohesive fix pass committed on `main` at `85bf34b` (all 125/125 resolved; BSD-3-Clause license added at `6c82050`).

---

## 1. Empirical Defect Profile (Baseline `06172a3`)

### By round and severity

| Round | HIGH | MEDIUM | LOW | Total | Notes |
| --- | ---: | ---: | ---: | ---: | --- |
| Round 1 | 34 | 19 | 3 | 56 | Core soundness, untyped IR, tautological self-check/replay, CLI/packaging |
| Round 2 | 10 | 14 | 0 | 24 | Scope/capture, CBV evaluation, DAG exponential blowups, lemma plumbing |
| Round 3 | 3 | 11 | 2 | 16 | Unsupported numeric/float/callback edge cases, UTF-16/JSON/log edges |
| Round 4 | 3 | 14 | 1 | 18 | Uninhabited types, unimported type hijacking, signed zero, `factsOf` gap |
| Round 5 | 1 | 7 | 3 | 11 | Module-qualified induction (`B.Box` vs `A.Box`), aliases, import order |
| **Total** | **51** | **65** | **9** | **125** | All 125 fixed in `85bf34b`; 0 rejected, 0 blocked |

### By primary file at baseline

| File | Findings | Share | Why it concentrated defects |
| --- | ---: | ---: | --- |
| `src/Prover/Prove.elm` | 74 | 59% | 7,000-line monolith mixing parsing/lowering, name resolution, type guesswork, tactics, elaboration, and contract collection |
| `src/Prover/Elm.elm` | 14 | 11% | Operational semantics, totality analysis, collection order, record strictness, safe-Int edge cases |
| `src/Prover/Spec.elm` | 13 | 10% | Untyped quantifiers/binders, non-total rule discharges, algebraic cancellation soundness, empty-domain elimination |
| `bin/elm-prove.js` | 7 | 6% | CLI arg parsing, lossy UTF-8, JSON numeric underflow, non-atomic bundle writes, symlink traversal, log injection |
| `src/Prover/Main.elm` | 5 | 4% | Replay goal trust, unbounded fuel decoding, stack-unsafe list decoding, permissive flag decoding, lone surrogates |
| `src/Prover/Check.elm` | 5 | 4% | Duplicate rule logic diverging from `Spec.elm`, non-tail recursion, cubic assumption dedup, exponential DAG equality, signed zero |
| `proofs/CheckProof.elm` | 2 | 2% | Non-universal `acceptSound` (0-step cert only) and `factsOf` lemmas that never exercised `Check.factsOf` |
| `package.json` | 2 | 2% | `npm pack` omitted compiled worker; `npm test` skipped stock `elm make` on `Proof.elm` and example proofs |
| `tests/*` | 3 | 2% | `Test.only`/`Test.skip` could leave suite green; rejection tests could pass without checking a proof; predictable temp path |

---

## 2. The 6 Core Causes Behind the 125 Defects

### Root Cause 1: Skipping a real compiler front-end (no canonical resolution or type checking)
**~35 of 125 findings (~40% of all HIGHs):** `C001`, `C002`, `C003`, `C010`, `C011`, `C012`, `C013`, `C014`, `C015`, `C016`, `C017`, `C030`, `C032`, `C036`, `C057`, `C059`, `C060`, `C063`, `C065`, `C081`, `C082`, `C089`, `C097`, `C098`, `C101`, `C115`, `C117`, `C118`.

Baseline `elm-prove` lowered raw Elm syntax directly into untyped expressions keyed by bare `String` names. That single omission produced an avalanche of soundness bugs:
* **No types on quantifiers, witnesses, or case splits:** Ill-typed witnesses (`C002`), ill-typed programs passing (`C032`), Boolean case splits on integers proving `False` (`C057`), integer successor axioms applied to fractions (`C082`), and universal elimination over uninhabited types proving `False` (`C097`).
* **No lexical or module scoping:** Global constants generalized as local variables (`C003`), local helpers overwriting each other (`C012`), forward `let` bindings turning into free variables (`C013`), wildcard imports leaking private names or shadowing locals (`C015`), local functions mistaken for built-ins (`C016`), same-named constructors or unimported types hijacking induction (`C011`, `C098`, `C115`), non-ASCII uppercase constructors lowered as variables (`C101`), transparent type aliases dropped (`C117`), and cross-module verification depending on file order (`C118`).

**What changed in `85bf34b`:** Introduced dedicated [src/Prover/Resolve.elm](../src/Prover/Resolve.elm) and [src/Prover/Typing.elm](../src/Prover/Typing.elm), separated bound local variables from qualified globals in the core IR, and threaded sorts/inhabitation through `Spec.elm` and `Check.elm`.

### Root Cause 2: Tautological verification ("self-grading homework") and missing negative controls
**~15 findings:** `C004`, `C005`, `C006`, `C007`, `C008`, `C009`, `C045`, `C046`, `C051`, `C055`, `C056`, `C100`.

Multiple verification gates checked a weaker proxy instead of the real invariant, with no automated mutation test to expose the gap:
* `CheckProof.acceptSound` only proved a single 0-step `[ NCompute 0 0 e e ]` certificate (`C004`), and `factsOf` lemmas never called `Check.factsOf` (`C100`).
* Self-check verified theorem *names* rather than *statements*, so replacing `acceptSound` with `claim Proof.true refl` still passed (`C005`).
* `replay` called `Check.accept prog cert.goal cert`, letting a tampered certificate validate against its own forged goal (`C006`).
* Certificate export omitted termination obligations (`C007`), empty runs and registrations passed as verified (`C045`, `C046`), tests never compiled `Proof.elm` or the example proof files with stock `elm make` (`C051`), and `Test.only`/`Test.skip` or vacuous rejection tests passed silently (`C055`, `C056`).

**What changed in `85bf34b`:** Added [src/Prover/Self.elm](../src/Prover/Self.elm) to independently construct and pin all 82 mandatory bootstrap statements, proved universal `CheckProof.acceptSound` over arbitrary programs/goals/certificates (`136 nodes, 181 spec steps`), made `Check.elm` consume opaque `Spec.Theorem` facts directly, derived replay obligations from source, and added 12 checker-mutation regressions plus stock Elm compilation checks to `npm test`.

### Root Cause 3: Loose operational semantics and silent fallbacks instead of fail-closed design
**~25 findings:** `C010`, `C018` to `C027`, `C040`, `C041`, `C054`, `C058`, `C061` to `C065`, `C076`, `C078`, `C083`, `C085`, `C099`, `C114`, `C116`, `C119`.

Every time the evaluator, lowering pass, or CLI encountered an unsupported construct or edge case and silently fell back to a default value instead of failing closed, it created a soundness hole:
* Floats became `0` (`C010`), GLSL shaders became `()` (`C065`), non-literal `inject` indices became `0` (`C076`), invalid contracts and partial `terminatesBy` vanished (`C027`, `C085`), bad Boolean CLI flags silently disabled verification (`C054`).
* Operational semantics deviated from Elm's strict CBV and runtime behavior: algebraic rules erased diverging terms (`C018`), arithmetic cancellation hid unsafe intermediates (`C019`), `modBy 0` and computed callbacks skipped totality (`C022`, `C023`, `C083`), primitives and record updates ran on unreduced operands (`C021`, `C062`), `Dict`/`Set` equality depended on insertion order (`C026`), duplicate/reordered record fields broke equality (`C058`, `C078`), and `+0.0` was conflated with `-0.0` (`C099`).

### Root Cause 4: Small-fixture blindness (asymptotic blowups and stack overflows)
**~15 findings:** `C034`, `C047`, `C048`, `C049`, `C066`, `C074`, `C075`, `C091`, `C092`, `C093`, `C094`, `C110`, `C111`, `C112`, `C125`.

Code tested only on tiny examples harbored classic functional-programming scaling cliffs:
* Non-tail recursion overflowed the JS stack on large certificates, 2,048-element JSON lists, and long source lists (`C047`, `C074`, `C091`).
* Tree-style traversal/substitution/equality on shared DAGs exploded exponentially (`C048`, `C066`, `C075`, `C110`).
* Repeated list `++`, repeated step counting, cubic record reduction, and unindexed assumption deduplication caused O(N^2)/O(N^3) latency (`C049`, `C094`, `C111`, `C125`).
* Unbounded fuel (`C034`) and unmemoized tactic search (`C092`, `C093`, `C112`) enabled non-terminating or redundant search.

### Root Cause 5: Competing machinery inside a 7,000-line monolith (`Prove.elm`)
**~23 findings:** `C028`, `C029`, `C031`, `C035`, `C037` to `C039`, `C042` to `C044`, `C067` to `C073`, `C077`, `C086` to `C088`, `C090`, `C102` to `C109`, `C120` to `C123`.

`Prove.elm` accounted for **59% of all defects (74/125)**. Parallel branches handled annotated vs inferred Boolean cases (`C073`), `when` conditions vs `case` specialization (`C106`), goal normalization vs hypothesis normalization (`C120`), direct calls vs partial/lambda calls (`C029`, `C088`, `C103`), and caller guards vs lambda-lifted helpers (`C104`). Fixing or propagating context in one path left sibling paths stale.

### Root Cause 6: Untested JS, CLI, JSON, and filesystem boundaries
**~12 findings:** `C033`, `C050`, `C052`, `C053`, `C079`, `C080`, `C084`, `C095`, `C096`, `C113`, `C124`.

The Node wrapper (`bin/elm-prove.js`) and `package.json` were treated as glue rather than a trust boundary: `npm pack` omitted `dist/elm-prove.js` (`C050`), certificate writes could clobber source files or prior valid bundles on failure (`C033`), `JSON.parse` silently rounded oversized ints and underflowed tiny fractions into integer indices (`C084`, `C124`), lossy UTF-8 and lone surrogates altered literals (`C095`, `C113`), symlinks were skipped (`C079`), and unescaped newlines in theorem names could forge CLI summary rows (`C096`).

---

## 3. Tooling That Would Have Sidestepped ~75% of These Defects Automatically

Note what `85bf34b` already added to `npm test` (stock `elm make` of `Proof.elm` + self-proofs + example proofs, 28 Elm fuzz/unit tests, 48 Node/CLI/mutation/regression tests, and 82 pinned self-check theorems) versus the **preventative tooling still worth building** so new features or future refactors cannot reintroduce entire defect classes.

### Tool 1: Real Elm compiler front-end as the canonical input boundary (highest structural leverage)
* **Defect class eliminated:** Root Cause 1 (~35 findings, including nearly half of all HIGHs).
* **Analysis question for the next agent:** Right now `elm-prove` maintains its own Elm parser, lexical resolver (`Resolve.elm`), and type checker (`Typing.elm`). Evaluate whether `elm-prove` should:
  1. Require `elm make` (or a thin `eco` / `elm-compiler` canonical-AST dump) as a mandatory preflight/frontend so ill-typed Elm, shadowed imports, alias expansion, and module-order errors are resolved once by the authoritative Elm compiler, OR
  2. Keep the standalone zero-dependency Elm frontend (`Resolve.elm` + `Typing.elm`), but add a **differential frontend fuzzer** comparing `elm-prove`'s resolution/typing verdicts directly against `elm make` on generated multi-module projects.
* **Why it matters:** Every time Elm syntax or module rules are re-implemented in a custom parser/resolver, drift against stock `elm make` becomes a recurring source of soundness bugs.

### Tool 2: Differential semantics fuzzer (`Elm.reduce` vs real `elm make` + Node)
* **Defect class eliminated:** Root Cause 3 (~20 findings: `C010`, `C014`, `C019`, `C021`, `C022`, `C025`, `C026`, `C058`, `C062`, `C064`, `C078`, `C082`, `C088`, `C099`, `C114`, `C119`).
* **Design:** Generate random small, well-typed Elm expressions covering boundary domains:
  * Integers around `0`, `-1`, `±2^31`, `±2^53 - 1`, `//`, `modBy 0`, overflow intermediates.
  * Floats (`+0.0`, `-0.0`, `NaN`, `Infinity`, fractions).
  * `Dict` and `Set` built under shuffled insertion orders, `Array`, `List`, `Tuple`, `Char`, `String`, Unicode constructors, records with reordered fields, partial applications, lambdas, and short-circuit `&&` / `||` with a diverging branch.
* **Oracle:** Compile and run the generated expression under real `elm make` + Node (with a timeout for expected divergence) and compare against `Prover.Elm.stepTotal` / `Check.reduce`. Any discrepancy (other than explicitly rejected unsupported constructs like floats/GLSL, which must fail closed!) fails CI immediately.

### Tool 3: Automated mutation testing gate on kernel, checker, and bootstrap proofs
* **Defect class eliminated:** Root Cause 2 (~15 findings: `C004` to `C007`, `C045`, `C046`, `C055`, `C056`, `C100`).
* **Current baseline:** `tests/cli.test.js` now runs 12 hand-written checker mutations and checks weakening all 82 pinned bootstrap statements to `True`.
* **Next step:** Generalize into a systematic `npm run test:mutate` script that:
  1. Mutates every `Spec.step` / `Check.expandUsing` branch (dropping a guard, swapping operands, returning `Just` on failure) and asserts `self-check` or `ProverTest` fails.
  2. Mutates every field of exported `.cert.json` bundles (goal, rule tag, fuel, node index, type binding, theorem list completeness) and asserts `replay --spec` fails.
  3. Injects vacuous test cases (empty proof project, `Test.only`, `Test.skip`) and asserts the test runner exits non-zero.

### Tool 4: Static Elm AST lints (`elm-review` or custom AST gate)
* **Defect class eliminated:** Root Causes 3, 4, and 5 (~30 findings).
* **Concrete rules to enforce in CI:**
  1. **No silent fallbacks in lowering/kernel/decoders:** Flag `_ ->` wildcard arms and `Maybe.withDefault` inside `Elm.elm`, `Spec.elm`, `Check.elm`, `Typing.elm`, `Resolve.elm`, and `Main.elm` unless carrying an explicit `-- fallback-ok: <reason>` annotation.
  2. **No hot-path quadratic/stack hazards:** Flag `acc ++ [ x ]`, `List.member` inside recursive functions, and non-tail-recursive folds over `List` / `Array` / certificate nodes.
  3. **Kernel dependency boundary:** Verify mechanically that `Elm.elm`, `Spec.elm`, and `Typing.elm` never import untrusted modules (`Prove.elm`, `Main.elm`, `Check.elm`) and stay within an explicit trusted-base LOC budget.
  4. **Monolith decomposition guard:** Track and shrink `Prove.elm` (currently still the largest module) by separating lowering, tactic search, contract verification, and elaboration behind typed intermediate representations so parallel code paths cannot drift.

### Tool 5: Scale, resource-ceiling, and packaged-artifact CI gate
* **Defect class eliminated:** Root Causes 4 and 6 (~20 findings: `C033`, `C034`, `C047` to `C053`, `C066`, `C074`, `C075`, `C079`, `C080`, `C084`, `C091` to `C096`, `C110` to `C113`, `C124`, `C125`).
* **Design:** Keep a dedicated fast `npm run test:boundaries` gate (run in CI and pre-release):
  * **Scale fixtures with wall-clock and stack caps:** 10,000-node certificate, 2,048-item JSON list, 800-field record, depth-23 shared formula DAG, 200 distinct assumptions, 8,000 theorem results, 50-function call graph.
  * **Real `npm pack` install check:** Pack tarball, install in an empty isolated temp dir with zero access to the repo tree, and run `elm-prove self-check` + `check --spec` + `replay --spec`.
  * **Boundary fuzz suite:** Invalid UTF-8 bytes, lone UTF-16 surrogates, JSON numbers outside `Number.MAX_SAFE_INTEGER` and underflowing floats (`1e-400`), symlink loops, read-only output targets, aliased source/output paths, and control characters/newlines in theorem names.

---

## 4. Suggested Starting Questions for the Analyzing Agent

1. **Trusted computing base (TCB) size vs clarity:** Inspect the current line counts and imports of `Elm.elm`, `Spec.elm`, `Typing.elm`, `Resolve.elm`, `Check.elm`, and `Self.elm` at `HEAD` (`6c82050`). Where can the TCB be made smaller or simpler without weakening any of the 125 fixes?
2. **Compiler frontend boundary:** Can `elm-prove` shell out to `elm make` (or parse `elm-stuff` / `eco` canonical interfaces) as an optional or default preflight check, eliminating drift between `Typing.elm`/`Resolve.elm` and the real Elm compiler?
3. **Breaking up `Prove.elm`:** Which responsibilities inside `src/Prover/Prove.elm` still have duplicate paths (elaboration, tactics, contract collection, omega/rewriting) and should be split into single-owner modules?
4. **Prioritized tooling ROI:** Given the current `tests/regressions.test.js` and `tests/cli.test.js` coverage, which of Tools 2, 3, and 4 gives the highest ongoing regression protection per hour of engineering effort?
