module Proof exposing
    ( Proof
    , Prop
    , Steps
    , and
    , assume
    , auto
    , byCases
    , claim
    , compute
    , discriminate
    , equal
    , evaluates
    , exists
    , false
    , forAll
    , implies
    , impossible
    , induct
    , inject
    , left
    , natInduct
    , not
    , omega
    , or
    , refl
    , requires
    , rewrite
    , rewriteRev
    , right
    , simp
    , split
    , terminatesBy
    , todo
    , trivial
    , true
    , use
    , when
    )

{-| Zero-syntax formal proof combinators for ordinary Elm programs.

Import `Proof` in your `proofs/*.elm` modules. Stock `elm make` and `elm-format`
accept every proof file unchanged, while `elm-prove` parses both your app and
proof modules, verifies every claim symbolically for all inputs, and checks
certificates through a self-verified kernel.

Proof modules should not be imported by your production `Main.elm`, so zero
proof code ships in your runtime bundle.

-}


{-| A verified proposition proof (opaque marker for `elm-prove`).
-}
type Proof
    = Proof


{-| A logical formula over Elm expressions.
-}
type Prop
    = Prop


{-| A proof script / hint guiding `elm-prove`'s untrusted certificate producer.
-}
type Steps
    = Steps


{-| State a proposition and supply proof steps discharging it.
-}
claim : Prop -> Steps -> Proof
claim _ _ =
    Proof


{-| Propositional equality between two Elm expressions of the same type.

The default `--target=exact` proves mathematical integer identities.
Concrete reductions require safe integers and use stock Elm division
and modulus. This does not establish behavior on every runtime.

With `--target=js`, input integers range from -(2^53 - 1) to 2^53 - 1.
Each arithmetic intermediate must remain safe. Integer division narrows
to signed 32 bits. With `--target=eco-native`, inputs are signed 64-bit
words. Addition, subtraction and multiplication wrap, so cancellation
holds even on overflow, but signed order can change. Native division by
zero and modulus by zero give zero. The minimum divided by -1 wraps.
Source integer literals must be safe on the verifier host in every mode.
Floating-point computation is outside these integer interpretations.

`--target=all` checks both runtimes independently. An unproved result
can mean that bounds were unavailable. Replay rechecks each saved target
unless you explicitly request a different one. Logical equality here
is distinct from a compiled `==` expression.

-}
equal : a -> a -> Prop
equal _ _ =
    Prop


{-| Relational CBV evaluation: `evaluates expr value` states `expr` reduces to `value`.
-}
evaluates : a -> a -> Prop
evaluates _ _ =
    Prop


{-| Logical truth.
-}
true : Prop
true =
    Prop


{-| Logical falsehood.
-}
false : Prop
false =
    Prop


{-| Logical negation.
-}
not : Prop -> Prop
not _ =
    Prop


{-| Conjunction (`P /\ Q`).
-}
and : Prop -> Prop -> Prop
and _ _ =
    Prop


{-| Disjunction (`P \/ Q`).
-}
or : Prop -> Prop -> Prop
or _ _ =
    Prop


{-| Implication (`P => Q`).
-}
implies : Prop -> Prop -> Prop
implies _ _ =
    Prop


{-| Universal quantification inside a proposition: `forAll (\x -> ...)`.
-}
forAll : (a -> Prop) -> Prop
forAll _ =
    Prop


{-| Existential quantification inside a proposition: `exists (\x -> ...)`.
-}
exists : (a -> Prop) -> Prop
exists _ =
    Prop


{-| Assume a boolean Elm condition (`cond == True`) while proving a `Proof`.
-}
when : Bool -> Proof -> Proof
when _ _ =
    Proof


{-| Assume a `Prop` hypothesis while proving a `Proof`.
-}
assume : Prop -> Proof -> Proof
assume _ _ =
    Proof


{-| Prove `equal a b` when both sides reduce to the same term.
-}
refl : Steps
refl =
    Steps


{-| Prove `equal a b` by bounded CBV reduction up to `fuel` steps on each side.
-}
compute : Int -> Steps
compute _ =
    Steps


{-| Rewrite the current goal using an equality `Proof` (left-to-right), then continue.
-}
rewrite : Proof -> Steps -> Steps
rewrite _ _ =
    Steps


{-| Rewrite the current goal using an equality `Proof` (right-to-left), then continue.
-}
rewriteRev : Proof -> Steps -> Steps
rewriteRev _ _ =
    Steps


{-| Apply an existing lemma (fully or partially applied) or induction hypothesis directly.
-}
use : a -> Steps
use _ =
    Steps


{-| Split a conjunction goal `and p q` into two sub-proofs.
-}
split : Steps -> Steps -> Steps
split _ _ =
    Steps


{-| Prove the left branch of a disjunction `or p q`.
-}
left : Steps -> Steps
left _ =
    Steps


{-| Prove the right branch of a disjunction `or p q`.
-}
right : Steps -> Steps
right _ =
    Steps


{-| Close an unreachable branch whose assumptions are contradictory.
-}
impossible : Steps
impossible =
    Steps


{-| Refute a contradictory constructor/literal equality (`True == False`, `Nothing == Just x`).
-}
discriminate : Proof -> Steps
discriminate _ =
    Steps


{-| Extract field equality from matching constructors (`Just a == Just b => a == b`).
-}
inject : Int -> Proof -> Steps -> Steps
inject _ _ _ =
    Steps


{-| Case-split on a boolean expression (`b == True` and `b == False`).
-}
byCases : Bool -> Steps -> Steps -> Steps
byCases _ _ _ =
    Steps


{-| Explicit structural induction hint on a named parameter.
-}
induct : a -> Steps
induct _ =
    Steps


{-| Strong induction on a non-negative `Int` (base `0` and step `n + 1`).
-}
natInduct : Int -> Steps -> Steps -> Steps
natInduct _ _ _ =
    Steps


{-| Untrusted bounded proof search (computes, rewrites, inducts, emits checked certificate).
-}
auto : Steps
auto =
    Steps


{-| Untrusted signed linear integer arithmetic solver (emits checked certificate over exact Int laws).
-}
omega : Steps
omega =
    Steps


{-| Simplify the goal using a list of equality lemmas and definitions.
-}
simp : List Proof -> Steps
simp _ =
    Steps


{-| Unfinished proof hole: prints remaining goal and hypotheses and fails verification.
-}
todo : Steps
todo =
    Steps


{-| Trivial proof for vacuous branches (e.g. `else trivial`).
-}
trivial : Proof
trivial =
    Proof


{-| Attach a checked precondition contract to an Elm function call: every caller in the app
must satisfy `cond` whenever calling `target`.
-}
requires : Bool -> a -> Proof
requires _ _ =
    Proof


{-| Certify a non-structural recursive Elm function by naming a non-negative integer measure
expression that strictly decreases on every recursive call.
-}
terminatesBy : a -> Int -> Proof
terminatesBy _ _ =
    Proof
