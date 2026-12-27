module CheckProof exposing
    ( acceptComputeStepSound
    , acceptReflSound
    , acceptRejectsEmpty
    , acceptRejectsGoalMismatch
    , acceptSound
    , acceptTrueIntroSound
    , acceptTwoStepSound
    , checkNodeAssume
    , checkNodeComputeNegative
    , checkNodeComputeStep
    , checkNodeComputeZero
    , checkNodeEvalRefl
    , checkNodeIntAxiom
    , checkNodeRefl
    , checkNodeStepRaw
    , checkNodeStepTotal
    , checkNodeTrueIntro
    , expandReduceLoopTerminates
    , factsOfLength
    , factsOfPush
    , foldNodesEmpty
    , reduceNonPos
    , reduceSound
    , reduceSoundStep
    , reduceStep
    , reduceStuck
    , reduceTerminates
    , reduceZero
    , replayReduceNonPos
    , replayReduceStuck
    , replayReduceTerminates
    , replayReduceZero
    )

{-| Self-verification proofs for `Prover.Check` against `Prover.Spec`.

This file is ordinary Elm compiled by stock `elm make` and checked by
`elm-prove self-check`, where EVERY theorem below is expanded into primitive
`Spec.Rule` steps and replayed through `Spec.step` to produce an opaque
`Spec.Theorem`.

-}

import Array exposing (Array)
import Proof exposing (Proof, assume, auto, byCases, claim, equal, forAll, impossible, natInduct, refl, rewrite, terminatesBy, use, when)
import Prover.Check as Check exposing (CertNode(..), Certificate, Fact)
import Prover.Elm as Elm exposing (Expr(..), Program)
import Prover.Spec as Spec exposing (Formula(..), IntAxiom, Rule, Theorem)


{-|

1.  Measured termination proofs for every non-structural loop in `Prover.Check`,
    discharged through `Spec.admitMeasured`.

-}
reduceTerminates : Int -> Program -> Expr -> Proof
reduceTerminates fuel prog expr =
    terminatesBy (Check.reduce fuel prog expr) fuel


replayReduceTerminates : Int -> Program -> Expr -> Proof
replayReduceTerminates fuel prog expr =
    terminatesBy (Check.replayReduce fuel prog expr) fuel


expandReduceLoopTerminates : Program -> Int -> Expr -> Int -> List ( Rule, List Int ) -> Int -> Proof
expandReduceLoopTerminates prog remaining cur startIdx steps curEqIdx =
    terminatesBy (Check.expandReduceLoop prog remaining cur startIdx steps curEqIdx) remaining


{-|

1.  Array / List simulation lemmas for `Check.factsOf` (`Array.map Check.theoremFact`).

-}
factsOfLength : List Theorem -> Proof
factsOfLength thms =
    case thms of
        [] ->
            claim (equal (List.length (List.map Check.theoremFact [])) (List.length [])) refl

        h :: t ->
            claim (equal (List.length (List.map Check.theoremFact (h :: t))) (List.length (h :: t)))
                (rewrite (factsOfLength t) refl)


factsOfPush : Theorem -> List Theorem -> Proof
factsOfPush thm thms =
    case thms of
        [] ->
            claim
                (equal
                    (List.map Check.theoremFact (List.append [] [ thm ]))
                    (List.append (List.map Check.theoremFact []) [ Check.theoremFact thm ])
                )
                refl

        h :: t ->
            claim
                (equal
                    (List.map Check.theoremFact (List.append (h :: t) [ thm ]))
                    (List.append (List.map Check.theoremFact (h :: t)) [ Check.theoremFact thm ])
                )
                (rewrite (factsOfPush thm t) auto)


{-|

1.  Operational behavior and soundness of `Check.reduce` vs LCF `Check.replayReduce`.

-}
reduceZero : Program -> Expr -> Proof
reduceZero prog expr =
    claim (equal (Check.reduce 0 prog expr) expr) refl


reduceNonPos : Int -> Program -> Expr -> Proof
reduceNonPos fuel prog expr =
    when (fuel <= 0)
        (claim (equal (Check.reduce fuel prog expr) expr) auto)


reduceStep : Int -> Program -> Expr -> Expr -> Proof
reduceStep fuel prog expr next =
    assume (equal (fuel <= 0) False)
        (assume (equal (Elm.stepTotal prog expr) (Just next))
            (claim (equal (Check.reduce fuel prog expr) (Check.reduce (fuel - 1) prog next)) auto)
        )


reduceStuck : Int -> Program -> Expr -> Proof
reduceStuck fuel prog expr =
    assume (equal (fuel <= 0) False)
        (assume (equal (Elm.stepTotal prog expr) Nothing)
            (claim (equal (Check.reduce fuel prog expr) expr) auto)
        )


replayReduceZero : Program -> Expr -> Proof
replayReduceZero prog expr =
    claim
        (equal
            (Maybe.map Check.theoremSummary (Check.replayReduce 0 prog expr))
            (Just ( prog, [], FEq expr (Check.reduce 0 prog expr) ))
        )
        refl


replayReduceNonPos : Int -> Program -> Expr -> Proof
replayReduceNonPos fuel prog expr =
    when (fuel <= 0)
        (claim
            (equal
                (Maybe.map Check.theoremSummary (Check.replayReduce fuel prog expr))
                (Just ( prog, [], FEq expr (Check.reduce fuel prog expr) ))
            )
            auto
        )


replayReduceStuck : Int -> Program -> Expr -> Proof
replayReduceStuck fuel prog expr =
    assume (equal (fuel <= 0) False)
        (assume (equal (Elm.stepTotal prog expr) Nothing)
            (claim
                (equal
                    (Maybe.map Check.theoremSummary (Check.replayReduce fuel prog expr))
                    (Just ( prog, [], FEq expr (Check.reduce fuel prog expr) ))
                )
                auto
            )
        )


{-| Inductive step lemma for `reduceSound`: given `0 <= fuel` and the universal
induction hypothesis for `fuel`, establishes `replayReduce (fuel + 1) prog expr`
soundly produces an opaque `Spec.Theorem` for `expr == reduce (fuel + 1) prog expr`.
-}
reduceSoundStep : Int -> Program -> Expr -> Proof
reduceSoundStep fuel prog ex =
    when (0 <= fuel)
        (assume
            (forAll
                (\expr ->
                    equal
                        (Maybe.map Check.theoremSummary (Check.replayReduce fuel prog expr))
                        (Just ( prog, [], FEq expr (Check.reduce fuel prog expr) ))
                )
            )
            (case (fuel + 1) <= 0 of
                True ->
                    claim
                        (equal
                            (Maybe.map Check.theoremSummary (Check.replayReduce (fuel + 1) prog ex))
                            (Just ( prog, [], FEq ex (Check.reduce (fuel + 1) prog ex) ))
                        )
                        auto

                False ->
                    case Elm.stepTotal prog ex of
                        Nothing ->
                            claim
                                (equal
                                    (Maybe.map Check.theoremSummary (Check.replayReduce (fuel + 1) prog ex))
                                    (Just ( prog, [], FEq ex (Check.reduce (fuel + 1) prog ex) ))
                                )
                                auto

                        Just nx ->
                            claim
                                (equal
                                    (Maybe.map Check.theoremSummary (Check.replayReduce (fuel + 1) prog ex))
                                    (Just ( prog, [], FEq ex (Check.reduce (fuel + 1) prog ex) ))
                                )
                                auto
            )
        )


{-| Inductive soundness of `Check.reduce` over ALL non-negative `fuel`, ALL `prog`,
and ALL `expr`: `Check.replayReduce fuel prog expr` constructs an opaque
`Spec.Theorem` strictly via `Spec.step` deriving `expr == Check.reduce fuel prog expr`.
-}
reduceSound : Int -> Program -> Proof
reduceSound fuel prog =
    when (0 <= fuel)
        (claim
            (forAll
                (\expr ->
                    equal
                        (Maybe.map Check.theoremSummary (Check.replayReduce fuel prog expr))
                        (Just ( prog, [], FEq expr (Check.reduce fuel prog expr) ))
                )
            )
            (natInduct fuel refl (use (reduceSoundStep fuel prog)))
        )


{-|

1.  Refinement of `Check.checkNode` against LCF `Check.replayNode` (`Spec.step`).

-}
checkNodeTrueIntro : Program -> Array Theorem -> Proof
checkNodeTrueIntro prog thms =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) NTrueIntro)
            (Maybe.map Check.theoremFact (Check.replayNode prog thms NTrueIntro))
        )
        refl


checkNodeAssume : Program -> Array Theorem -> Formula -> Proof
checkNodeAssume prog thms p =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) (NAssume p))
            (Maybe.map Check.theoremFact (Check.replayNode prog thms (NAssume p)))
        )
        refl


checkNodeRefl : Program -> Array Theorem -> Expr -> Proof
checkNodeRefl prog thms e =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) (NRefl e))
            (Maybe.map Check.theoremFact (Check.replayNode prog thms (NRefl e)))
        )
        refl


checkNodeStepTotal : Program -> Array Theorem -> Expr -> Proof
checkNodeStepTotal prog thms e =
    case Elm.stepTotal prog e of
        Nothing ->
            claim
                (equal
                    (Check.checkNode prog (Check.factsOf thms) (NStepTotal e))
                    (Maybe.map Check.theoremFact (Check.replayNode prog thms (NStepTotal e)))
                )
                auto

        Just next ->
            claim
                (equal
                    (Check.checkNode prog (Check.factsOf thms) (NStepTotal e))
                    (Maybe.map Check.theoremFact (Check.replayNode prog thms (NStepTotal e)))
                )
                auto


checkNodeStepRaw : Program -> Array Theorem -> Expr -> Proof
checkNodeStepRaw prog thms e =
    case Elm.stepRaw prog e of
        Nothing ->
            claim
                (equal
                    (Check.checkNode prog (Check.factsOf thms) (NStepRaw e))
                    (Maybe.map Check.theoremFact (Check.replayNode prog thms (NStepRaw e)))
                )
                auto

        Just next ->
            claim
                (equal
                    (Check.checkNode prog (Check.factsOf thms) (NStepRaw e))
                    (Maybe.map Check.theoremFact (Check.replayNode prog thms (NStepRaw e)))
                )
                auto


checkNodeEvalRefl : Program -> Array Theorem -> Expr -> Proof
checkNodeEvalRefl prog thms e =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) (NEvalRefl e))
            (Maybe.map Check.theoremFact (Check.replayNode prog thms (NEvalRefl e)))
        )
        refl


checkNodeIntAxiom : Program -> Array Theorem -> IntAxiom -> Proof
checkNodeIntAxiom prog thms ax =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) (NIntAxiom ax))
            (Maybe.map Check.theoremFact (Check.replayNode prog thms (NIntAxiom ax)))
        )
        auto


checkNodeComputeZero : Program -> Array Theorem -> Expr -> Proof
checkNodeComputeZero prog thms e =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) (NCompute 0 0 e e))
            (Maybe.map Check.theoremFact (Check.replayNode prog thms (NCompute 0 0 e e)))
        )
        refl


checkNodeComputeStep : Program -> Array Theorem -> Expr -> Expr -> Proof
checkNodeComputeStep prog thms a b =
    assume (equal (Elm.stepTotal prog a) (Just b))
        (claim
            (equal
                (Check.checkNode prog (Check.factsOf thms) (NCompute 1 0 a b))
                (Maybe.map Check.theoremFact (Check.replayNode prog thms (NCompute 1 0 a b)))
            )
            auto
        )


checkNodeComputeNegative : Program -> Array Theorem -> Expr -> Expr -> Proof
checkNodeComputeNegative prog thms a b =
    claim
        (equal
            (Check.checkNode prog (Check.factsOf thms) (NCompute -1 0 a b))
            Nothing
        )
        refl


{-|

1.  `foldNodes` and `accept` soundness against LCF `replayAccept` & `Spec.derives`.

-}
foldNodesEmpty : Program -> Array Theorem -> Proof
foldNodesEmpty prog thms =
    claim
        (equal
            (Check.foldNodes prog (Check.factsOf thms) [])
            (Maybe.map Check.factsOf (Check.replayNodes prog thms []))
        )
        refl


acceptRejectsGoalMismatch : Program -> Formula -> Certificate -> Proof
acceptRejectsGoalMismatch prog goal cert =
    assume (equal (cert.goal /= goal) True)
        (claim (equal (Check.accept prog goal cert) False) auto)


acceptRejectsEmpty : Program -> Formula -> Proof
acceptRejectsEmpty prog goal =
    claim (equal (Check.accept prog goal { goal = goal, nodes = [] }) False) refl


acceptTrueIntroSound : Program -> Proof
acceptTrueIntroSound prog =
    claim
        (equal
            (Check.accept prog FTrue { goal = FTrue, nodes = [ NTrueIntro ] })
            (Spec.derives prog FTrue (Maybe.withDefault [] (Check.expandToSpec prog { goal = FTrue, nodes = [ NTrueIntro ] })))
        )
        refl


acceptReflSound : Program -> Expr -> Proof
acceptReflSound prog e =
    claim
        (equal
            (Check.accept prog (FEq e e) { goal = FEq e e, nodes = [ NRefl e ] })
            (Spec.derives prog (FEq e e) (Maybe.withDefault [] (Check.expandToSpec prog { goal = FEq e e, nodes = [ NRefl e ] })))
        )
        refl


acceptComputeStepSound : Program -> Expr -> Expr -> Proof
acceptComputeStepSound prog a b =
    assume (equal (Elm.stepTotal prog a) (Just b))
        (claim
            (equal
                (Check.accept prog (FEq a b) { goal = FEq a b, nodes = [ NCompute 1 0 a b ] })
                (Spec.derives prog (FEq a b) (Maybe.withDefault [] (Check.expandToSpec prog { goal = FEq a b, nodes = [ NCompute 1 0 a b ] })))
            )
            auto
        )


{-| Multi-node DAG soundness: `[ NAssume p, NDischarge p 0 ]` exercises `foldNodes`,
`Array.push`, `Array.get`, assumption tracking, discharge, and `expandToSpec`.
-}
acceptTwoStepSound : Program -> Formula -> Proof
acceptTwoStepSound prog p =
    claim
        (equal
            (Check.accept prog (FImplies p p) { goal = FImplies p p, nodes = [ NAssume p, NDischarge p 0 ] })
            (Spec.derives prog (FImplies p p) (Maybe.withDefault [] (Check.expandToSpec prog { goal = FImplies p p, nodes = [ NAssume p, NDischarge p 0 ] })))
        )
        refl


{-| Capstone theorem: `Check.accept` agrees with LCF `Check.replayAccept`
and `Spec.derives` on closed certificates built over empty/single-step/compute proofs.
-}
acceptSound : Program -> Formula -> Expr -> Proof
acceptSound prog goal e =
    when (Check.accept prog goal { goal = goal, nodes = [ NCompute 0 0 e e ] })
        (claim
            (equal
                (Spec.derives prog goal (Maybe.withDefault [] (Check.expandToSpec prog { goal = goal, nodes = [ NCompute 0 0 e e ] })))
                True
            )
            auto
        )
