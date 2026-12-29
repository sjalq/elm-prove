# Elegantio

## Keep the operation until its obligation is discharged

**Delete the default from `safeArithmetic` that substitutes a blocked expression’s children for the operation itself.** Checking `f` and `x` separately can miss the addition inside `f x`. Keep the application intact until its obligation has been discharged.

The proposed fix in `strict` alone misses a path where `strict` correctly refuses to proceed. Start at the `Blocked` arm in [Elm.elm](../src/Prover/Elm.elm#L1471).

These are static predictions on the cycle 5 working tree. Reproduce them before editing. Keep rules, generators and assertions in Elm, with Node limited to process and file I/O.

## Reproduce the distinction first

Use the JavaScript target with symbolic `n` and `b`.

```elm
add1 : Int -> Int
add1 x =
    x + 1

probe : Bool -> Int -> Int
probe b n =
    add1 (if b then modBy n 1 else 9007199254740991)
```

Compare the application in `probe` with the same application after replacing `modBy n 1` with `0`. For `b = False` both execute exactly the same addition. Making the other branch harder to analyze cannot justify that addition. The result is outside the JS safe-integer contract even though this particular sum is representable.

The snapshot suggests the following path.

1. `defined` cannot establish a nonzero modulus for symbolic `n`. In `operand`, the retry with `RequireOperand` depends on totality. The application can therefore stay `Blocked`.
2. `safeArithmetic` falls back to `children`. It schedules the global name and the argument separately. A named function is already a value, and the name has no syntactic children. The addition in the function body disappears.
3. The same loss can occur for the bare call, before any enclosing `let` or lambda discards the result. Tightening `canPass` alone cannot fix this path.

Test the bare expression first. Then test an ignored argument, an unused strict binding and a constructor payload. Replace the named function with an inline lambda as a diagnostic control. For an observable rounding example, use `cancel x = (x + 2) - 2`. At the same maximum input stock JS yields `9007199254740990`. Check the actual stock result separately from the safe-integer policy.

**Keep the claims separate.** Record the verdict from `Elm.safeArithmetic`, the kernel's final `Spec.closed` verdict, and actual generation and replay. Try the existing `RForAllElim` path through `permittedInstance` and `strictEquality`, which deliberately permits some common arguments of unknown totality. A rejected proof for an unrelated typing, totality or source mismatch is inconclusive. A helper discrepancy alone does not establish that a false theorem can close. If the discrepancy does not reproduce, stop and update the diagnosis before changing the kernel.

## Smallest implementation worth trying

### 1. Make decomposition an explicit decision

Use the existing `Progress`, `inContext` and worklist. Preserve the difference between “no deterministic step” and “the children contain every remaining numerical obligation.” Only the latter licenses decomposition.

| Situation | What inspection may do |
|---|---|
| Selected branch or ordinary step | Continue with the selected expression in its enclosing context. |
| Unresolved choice that affects a result | Keep the test and pass the enclosing operation to each reachable alternative through the existing `Alternatives` continuation. |
| Inert structure with no local obligation | Visit its relevant parts once, sharing the existing budget. |
| Blocked application, projection or primitive | Retain the operation. Establish its premise, expose a relevant choice, or report insufficient evidence. Never silently treat the list of children as the whole computation. |

Start with `EApp`. When the argument exposes a choice, lift each result through the existing application frame using `inContext`. When it stays unresolved, checking a bare `EGlobal` cannot stand in for checking the saturated call. Preserve partial applications as values. If `Blocked` has already lost the distinction, split that outcome privately or reuse `Unbounded` where a required numeric bound is genuinely missing. Avoid a second full case analysis of `Expr` in `safeArithmetic`. Keep unknown separate from unsafe. Rejecting every blocked expression would lose valid proofs.

Keep `stepRaw` and `stepTotal` deterministic and preserve their replay step counts. Inspection can expose a symbolic choice without claiming that execution selected a branch. Do not use totality as a prerequisite for *looking at* a choice. The right to *discard* an operand is a separate question.

### 2. Remove the second pass if the evidence allows it

Try having inspection expose relevant choices on the first visit. If the same cases and costs hold, remove `Demand`, `operandMode`, the retry in `operand` and the second `matchArms` call in `safeArithmetic`. Check `unfold` first. It also uses demand to suspend recursive calls. Blindly forcing all alternatives may turn a linear proof into an exponential search. Preserve the C042 zero-fuel positive control and benchmark the 82 self-proofs before deleting that distinction.

Share the decision currently repeated in `strict` and `advance`. One private operand function should tell both callers whether to continue or propagate progress. Keep the tail call in `advance.walk` syntactically direct. Wrapping every iteration in `strict ... (\_ -> walk ...)` risks losing Elm's tail-call optimization. Audit the cons-spine tail and saturated `unfold` arguments before removing their checks. An extra check is redundant only if every path to it already establishes its premise.

### 3. Leave the independent facts independent

- **Range and evaluation.** `Numeric.bound Divide` describes the range of a successful result. JS integer division can have a bounded result even with an unknown input magnitude. Keep that useful fact. Require separate evidence for demanded input computations. Compare `(x // 1) + 2` with `((x + 2) // 1) + 0` and put the risky sum in the divisor too. A small output cannot excuse an unsafe input. Check both the caller of `magnitudeBound` and the closed proof before changing `Numeric.bound`.
- **Closure and application.** Creating a closure does not execute its body. Claiming a law about the function or specializing it creates separate proof obligations. Keep the delayed-lambda regressions. Deleting all body inspection would lose them.
- **Target and law.** Preserve mathematical `Exact`, JS intermediate bounds and Eco native wrapping as distinct interpretations. Addition can preserve a ring identity while invalidating signed order. Keep the target-specific checks in `Spec.checkedAxiom` and `orderPreserved`.
- **Termination and arithmetic.** A decreasing measure proves descent. It says nothing about the size of an accumulator. Never treat a suspended recursive call as an induction hypothesis for numeric safety.

## One property, many contexts

Generalize the **test** before generalizing the kernel. Reuse `tests/TargetCli.elm` (`strict`, `strictFailures`, `strictJs`), the `boundary` cases in `tests/ProverTest.elm` and the stock controls in `tests/Differential.elm`. The current suite already covers basic discarded arguments, strict lets, case payloads and a recursive square. Extend those fixtures with a small Elm table of typed contexts and independently labelled operands.

| Context containing `e` | Obligation exercised |
|---|---|
| `e` | Keep a blocked callee attached to its argument. |
| `let ignored = e in 0` and `(\_ -> 0) e` | Check the strict operand before its value disappears. |
| `{ keep = 0, drop = e }.keep` and `case Just e of ...` | Preserve discarded record and constructor fields. |
| `if True then 0 else e` | Skip a genuinely unreachable operation. |
| `(\x -> x + 2) e` | Check the parent operation too. A safe child can make its parent unsafe. |

For the strict, otherwise harmless contexts, a reachable violation in `e` must survive wrapping. Require each safe neighbor to pass independently. Two equally wrong verdicts do not prove agreement. Use the bare call and a nested pair of contexts to catch lost continuations. Preserve real positive cases for dead branches, short-circuiting, bounded arithmetic, delayed bodies, large flat lists and historical replay.

The induction is over **checked transitions**, not arbitrary source syntax. Fix the target, scope and assumptions. At every transition, each demanded numeric operation is either justified there or retained in the residual work with its enclosing context. Literals use the existing representation checks. A strict frame preserves the child's pending work and accounts for its own operation. A choice preserves the test and every feasible arm. Substitution rechecks affected premises. Recursion needs a finite checked derivation or a separately established invariant. Exhausted fuel proves nothing. This explains why the same rule can cover many frames and exactly where that argument stops.

## Evidence required before merging

1. Demonstrate the blocked-call discrepancy on the old revision and retain an independently valid neighbor. If another layer blocks the certificate, document which one.
2. Mutate the repaired inspection path to forget a blocked callee. The bare and wrapped cases should detect it. Separately skip inspection of a total strict operand before stepping it. The discarded-operand controls should detect that mutation. Mutating only `canPass` is weak because `Unbounded` can fire first.
3. Run the existing focused Elm, differential, target, mutation and historical replay checks, then the complete release suite. Compare clean and incremental builds, self-check time, peak memory and scale behavior on matching inputs. Keep fuel, size limits, valid proof coverage and independent runtime checks intact.
4. Show the deleted decisions and net production changes across all files. Keep the smaller change if removing demand causes a compatibility or cost regression. Avoid new guard solvers, proof caches, policy registries and parallel test runners.

## Work to skip

`Typing` already validates `EInt` and `EWide`. `Verification.status` already distinguishes registration from proof, and the target CLI tests exercise that distinction. `Sites.collect` already shares guarded call discovery between contracts and termination. Preserve those owners. No new framework is needed to make these mechanisms look alike.

**Review provenance.** Neon XHigh challenged the initial strict-only proposal. Its input ended partway through `Spec.elm`. I checked the omitted source and current tests locally. The most useful change from that review is to preserve a blocked application as one operation. Keep the iterative walker and the existing range analysis.
