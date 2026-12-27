module Prover.Check exposing
    ( CertNode(..)
    , Certificate
    , Fact
    , accept
    , checkNode
    , expandNodesLoop
    , expandOneNode
    , expandReduceChain
    , expandReduceLoop
    , expandToSpec
    , factsOf
    , foldNodes
    , reduce
    , replayAccept
    , replayCert
    , replayNode
    , replayNodes
    , replayReduce
    , theoremFact
    , theoremSummary
    )

{-| Fast production certificate checker for `elm-prove`.

Validates a flat, topologically ordered DAG certificate in a single
`List.foldl` pass, using bounded small-step reduction `Compute(n, m)` so
computational proofs stay compact without adding NbE or strong normalization
to the trusted base.

`proofs/CheckProof.elm` proves `accept` sound against `Prover.Spec`, and
`Prover.Spec.step` independently verifies that proof during bootstrap.

-}

import Array exposing (Array)
import Dict
import Prover.Elm as Elm exposing (Expr(..), PrimOp(..), Program)
import Prover.Spec as Spec exposing (Formula(..), IntAxiom, Rule(..), Theorem)
import Set


type alias Fact =
    { assumptions : List Formula
    , conclusion : Formula
    }


type CertNode
    = NTrueIntro
    | NAssume Formula
    | NDischarge Formula Int
    | NModusPonens Int Int
    | NAndIntro Int Int
    | NAndLeft Int
    | NAndRight Int
    | NOrLeft Formula Int
    | NOrRight Formula Int
    | NOrElim Int Int Int
    | NNotIntro Formula Int
    | NNotElim Int Int
    | NExFalso Formula Int
    | NRefl Expr
    | NSym Int
    | NTrans Int Int
    | NCompute Int Int Expr Expr
    | NStepTotal Expr
    | NStepRaw Expr
    | NEvalRefl Expr
    | NEvalTrans Int Int
    | NSubst String Formula Int Int
    | NCtorDisj Int
    | NCtorInj Int Int
    | NForAllIntro String Int
    | NForAllElim Expr Int
    | NExistsIntro Expr String Formula Int
    | NInduct String String Formula (List ( String, List String )) (List Int)
    | NNatInduct String Formula Int Int
    | NBoolCases Expr Int Int
    | NIntAxiom IntAxiom


type alias Certificate =
    { goal : Formula
    , nodes : List CertNode
    }


{-| Bounded call-by-value total reduction: executes at most `fuel` deterministic
steps of `Elm.stepTotal`. Running out of fuel simply stops early and can never
manufacture an unsound equality.
-}
reduce : Int -> Program -> Expr -> Expr
reduce fuel prog expr =
    if fuel <= 0 then
        expr

    else
        case Elm.stepTotal prog expr of
            Just next ->
                reduce (fuel - 1) prog next

            Nothing ->
                expr


{-| Validate one DAG node using only already-validated earlier facts in `table`.
-}
checkNode : Program -> Array Fact -> CertNode -> Maybe Fact
checkNode prog table node =
    case node of
        NTrueIntro ->
            Just { assumptions = [], conclusion = FTrue }

        NAssume p ->
            Just { assumptions = [ p ], conclusion = p }

        NDischarge p idx ->
            Array.get idx table
                |> Maybe.map
                    (\f ->
                        { assumptions = List.filter (\h -> h /= p) f.assumptions
                        , conclusion = FImplies p f.conclusion
                        }
                    )

        NModusPonens impIdx argIdx ->
            Maybe.map2
                (\imp arg ->
                    case imp.conclusion of
                        FImplies p q ->
                            if p == arg.conclusion then
                                Just { assumptions = dedup (imp.assumptions ++ arg.assumptions), conclusion = q }

                            else
                                Nothing

                        _ ->
                            Nothing
                )
                (Array.get impIdx table)
                (Array.get argIdx table)
                |> Maybe.andThen identity

        NAndIntro aIdx bIdx ->
            Maybe.map2
                (\a b ->
                    { assumptions = dedup (a.assumptions ++ b.assumptions)
                    , conclusion = FAnd a.conclusion b.conclusion
                    }
                )
                (Array.get aIdx table)
                (Array.get bIdx table)

        NAndLeft idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FAnd p _ ->
                                Just { assumptions = f.assumptions, conclusion = p }

                            _ ->
                                Nothing
                    )

        NAndRight idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FAnd _ q ->
                                Just { assumptions = f.assumptions, conclusion = q }

                            _ ->
                                Nothing
                    )

        NOrLeft q idx ->
            Array.get idx table
                |> Maybe.map (\f -> { assumptions = f.assumptions, conclusion = FOr f.conclusion q })

        NOrRight p idx ->
            Array.get idx table
                |> Maybe.map (\f -> { assumptions = f.assumptions, conclusion = FOr p f.conclusion })

        NOrElim dIdx lIdx rIdx ->
            Maybe.map3
                (\d l r ->
                    case ( d.conclusion, l.conclusion, r.conclusion ) of
                        ( FOr p q, FImplies p1 c1, FImplies q1 c2 ) ->
                            if p == p1 && q == q1 && c1 == c2 then
                                Just
                                    { assumptions = dedup (d.assumptions ++ l.assumptions ++ r.assumptions)
                                    , conclusion = c1
                                    }

                            else
                                Nothing

                        _ ->
                            Nothing
                )
                (Array.get dIdx table)
                (Array.get lIdx table)
                (Array.get rIdx table)
                |> Maybe.andThen identity

        NNotIntro p idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FImplies p1 FFalse ->
                                if p == p1 then
                                    Just { assumptions = f.assumptions, conclusion = FNot p }

                                else
                                    Nothing

                            _ ->
                                Nothing
                    )

        NNotElim nIdx pIdx ->
            Maybe.map2
                (\np p ->
                    case np.conclusion of
                        FNot p1 ->
                            if p1 == p.conclusion then
                                Just { assumptions = dedup (np.assumptions ++ p.assumptions), conclusion = FFalse }

                            else
                                Nothing

                        _ ->
                            Nothing
                )
                (Array.get nIdx table)
                (Array.get pIdx table)
                |> Maybe.andThen identity

        NExFalso q idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        if f.conclusion == FFalse then
                            Just { assumptions = f.assumptions, conclusion = q }

                        else
                            Nothing
                    )

        NRefl e ->
            Just { assumptions = [], conclusion = FEq e e }

        NSym idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FEq a b ->
                                Just { assumptions = f.assumptions, conclusion = FEq b a }

                            _ ->
                                Nothing
                    )

        NTrans aIdx bIdx ->
            Maybe.map2
                (\f1 f2 ->
                    case ( f1.conclusion, f2.conclusion ) of
                        ( FEq a b, FEq b2 c ) ->
                            if b == b2 then
                                Just { assumptions = dedup (f1.assumptions ++ f2.assumptions), conclusion = FEq a c }

                            else
                                Nothing

                        _ ->
                            Nothing
                )
                (Array.get aIdx table)
                (Array.get bIdx table)
                |> Maybe.andThen identity

        NCompute fuelL fuelR lhs rhs ->
            if fuelL >= 0 && fuelR >= 0 && reduce fuelL prog lhs == reduce fuelR prog rhs then
                Just { assumptions = [], conclusion = FEq lhs rhs }

            else
                Nothing

        NStepTotal e ->
            Elm.stepTotal prog e
                |> Maybe.map (\e2 -> { assumptions = [], conclusion = FEq e e2 })

        NStepRaw e ->
            Elm.stepRaw prog e
                |> Maybe.map (\e2 -> { assumptions = [], conclusion = FEval e e2 })

        NEvalRefl e ->
            Just { assumptions = [], conclusion = FEval e e }

        NEvalTrans aIdx bIdx ->
            Maybe.map2
                (\f1 f2 ->
                    case ( f1.conclusion, f2.conclusion ) of
                        ( FEval a b, FEval b2 c ) ->
                            if b == b2 then
                                Just { assumptions = dedup (f1.assumptions ++ f2.assumptions), conclusion = FEval a c }

                            else
                                Nothing

                        _ ->
                            Nothing
                )
                (Array.get aIdx table)
                (Array.get bIdx table)
                |> Maybe.andThen identity

        NSubst var tmpl eqIdx bodyIdx ->
            Maybe.map2
                (\eqF bodyF ->
                    case eqF.conclusion of
                        FEq a b ->
                            if Spec.substFormula var a tmpl == bodyF.conclusion then
                                Just
                                    { assumptions = dedup (eqF.assumptions ++ bodyF.assumptions)
                                    , conclusion = Spec.substFormula var b tmpl
                                    }

                            else
                                Nothing

                        _ ->
                            Nothing
                )
                (Array.get eqIdx table)
                (Array.get bodyIdx table)
                |> Maybe.andThen identity

        NCtorDisj idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FEq a b ->
                                if Elm.headsDistinct a b then
                                    Just { assumptions = f.assumptions, conclusion = FFalse }

                                else
                                    Nothing

                            _ ->
                                Nothing
                    )

        NCtorInj fieldIdx idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FEq (ECtor c1 args1) (ECtor c2 args2) ->
                                if c1 == c2 && List.length args1 == List.length args2 then
                                    Maybe.map2
                                        (\x y -> { assumptions = f.assumptions, conclusion = FEq x y })
                                        (getAt fieldIdx args1)
                                        (getAt fieldIdx args2)

                                else
                                    Nothing

                            _ ->
                                Nothing
                    )

        NForAllIntro x idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        if List.any (\h -> Set.member x (Spec.formulaFreeVars h)) f.assumptions then
                            Nothing

                        else
                            Just { assumptions = f.assumptions, conclusion = FForAll x f.conclusion }
                    )

        NForAllElim e idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        case f.conclusion of
                            FForAll x body ->
                                if Elm.isTotalExpr prog e then
                                    Just { assumptions = f.assumptions, conclusion = Spec.substFormula x e body }

                                else
                                    Nothing

                            _ ->
                                Nothing
                    )

        NExistsIntro e x body idx ->
            Array.get idx table
                |> Maybe.andThen
                    (\f ->
                        if Elm.isTotalExpr prog e && f.conclusion == Spec.substFormula x e body then
                            Just { assumptions = f.assumptions, conclusion = FExists x body }

                        else
                            Nothing
                    )

        NInduct typeName varName body ctorVars branchIdxs ->
            lookupAll branchIdxs table
                |> Maybe.andThen (checkInductBranches prog typeName varName body ctorVars)

        NNatInduct varName body baseIdx stepIdx ->
            Maybe.map2
                (\baseF stepF ->
                    let
                        baseExpected =
                            Spec.substFormula varName (EInt 0) body

                        stepExpected =
                            Spec.substFormula varName (EPrim PAdd [ EVar varName, EInt 1 ]) body

                        nonNegHyp =
                            FEq (EPrim PLe [ EInt 0, EVar varName ]) (EBool True)

                        stepHyps =
                            stepF.assumptions
                                |> List.filter (\h -> h /= body && h /= nonNegHyp)

                        varLeaks =
                            List.any (\h -> Set.member varName (Spec.formulaFreeVars h)) (baseF.assumptions ++ stepHyps)
                    in
                    if baseF.conclusion == baseExpected && stepF.conclusion == stepExpected && not varLeaks then
                        Just
                            { assumptions = dedup (baseF.assumptions ++ stepHyps)
                            , conclusion = FForAll varName (FImplies nonNegHyp body)
                            }

                    else
                        Nothing
                )
                (Array.get baseIdx table)
                (Array.get stepIdx table)
                |> Maybe.andThen identity

        NBoolCases bExpr tIdx fIdx ->
            Maybe.map2
                (\tF fF ->
                    if Elm.isTotalExpr prog bExpr && tF.conclusion == fF.conclusion then
                        let
                            hT =
                                List.filter (\h -> h /= FEq bExpr (EBool True)) tF.assumptions

                            hF =
                                List.filter (\h -> h /= FEq bExpr (EBool False)) fF.assumptions
                        in
                        Just { assumptions = dedup (hT ++ hF), conclusion = tF.conclusion }

                    else
                        Nothing
                )
                (Array.get tIdx table)
                (Array.get fIdx table)
                |> Maybe.andThen identity

        NIntAxiom ax ->
            Spec.step prog (RIntAxiom ax) []
                |> Maybe.map (\thm -> { assumptions = Spec.assumptionsOf thm, conclusion = Spec.conclusionOf thm })


checkInductBranches :
    Program
    -> String
    -> String
    -> Formula
    -> List ( String, List String )
    -> List Fact
    -> Maybe Fact
checkInductBranches prog typeName varName body ctorVars branchFacts =
    case Dict.get typeName prog.types of
        Nothing ->
            Nothing

        Just typeDecl ->
            if List.length typeDecl.ctors /= List.length ctorVars || List.length typeDecl.ctors /= List.length branchFacts then
                Nothing

            else
                checkInductLoop varName body typeDecl.ctors ctorVars branchFacts []


checkInductLoop :
    String
    -> Formula
    -> List Elm.CtorDecl
    -> List ( String, List String )
    -> List Fact
    -> List Formula
    -> Maybe Fact
checkInductLoop varName body ctors ctorVars facts accHyps =
    case ( ctors, ctorVars, facts ) of
        ( [], [], [] ) ->
            Just { assumptions = dedup accHyps, conclusion = FForAll varName body }

        ( ctor :: rC, ( cName, vars ) :: rV, br :: rF ) ->
            let
                distinctVars =
                    Set.size (Set.fromList vars) == List.length vars

                patternExpr =
                    ECtor ctor.name (List.map EVar vars)

                expectedConcl =
                    Spec.substFormula varName patternExpr body

                ihFormulas =
                    ctor.recFields
                        |> List.filterMap (\i -> getAt i vars)
                        |> List.map (\v -> Spec.substFormula varName (EVar v) body)

                remHyps =
                    List.foldl (\ih hs -> List.filter (\h -> h /= ih) hs) br.assumptions ihFormulas

                varSet =
                    Set.fromList vars

                leaks =
                    List.any (\h -> not (Set.isEmpty (Set.intersect varSet (Spec.formulaFreeVars h)))) remHyps
                        || List.any (\v -> v /= varName && Set.member v (Spec.formulaFreeVars body)) vars
            in
            if
                cName
                    == ctor.name
                    && List.length vars
                    == ctor.arity
                    && distinctVars
                    && br.conclusion
                    == expectedConcl
                    && not leaks
            then
                checkInductLoop varName body rC rV rF (accHyps ++ remHyps)

            else
                Nothing

        _ ->
            Nothing


{-| Structural fold over a topologically ordered list of certificate nodes.
-}
foldNodes : Program -> Array Fact -> List CertNode -> Maybe (Array Fact)
foldNodes prog table nodes =
    case nodes of
        [] ->
            Just table

        node :: rest ->
            checkNode prog table node
                |> Maybe.andThen (\fact -> foldNodes prog (Array.push fact table) rest)


{-| Production acceptance verdict: validates every DAG node in order and checks
that the final node has zero open assumptions and matches `goal`.
-}
accept : Program -> Formula -> Certificate -> Bool
accept prog goal cert =
    if cert.goal /= goal then
        False

    else
        case foldNodes prog Array.empty cert.nodes of
            Nothing ->
                False

            Just finalTable ->
                case Array.get (Array.length finalTable - 1) finalTable of
                    Just lastFact ->
                        List.isEmpty lastFact.assumptions && lastFact.conclusion == goal

                    Nothing ->
                        False


{-| Extract the erased `Fact` from an opaque `Spec.Theorem`.
-}
theoremFact : Theorem -> Fact
theoremFact thm =
    { assumptions = Spec.assumptionsOf thm
    , conclusion = Spec.conclusionOf thm
    }


{-| Extract `(program, assumptions, conclusion)` from an opaque `Spec.Theorem`.
-}
theoremSummary : Theorem -> ( Program, List Formula, Formula )
theoremSummary thm =
    ( Spec.programOf thm, Spec.assumptionsOf thm, Spec.conclusionOf thm )


{-| Map an array of opaque `Spec.Theorem` values to their erased `Fact` table.
-}
factsOf : Array Theorem -> Array Fact
factsOf thms =
    Array.map theoremFact thms


{-| Pure LCF replay of `reduce`: builds an opaque `Spec.Theorem` proving
`expr == reduce fuel prog expr` using ONLY `Spec.step` (`RRefl`, `RStepTotal`, `RTrans`).
-}
replayReduce : Int -> Program -> Expr -> Maybe Theorem
replayReduce fuel prog expr =
    if fuel <= 0 then
        Spec.step prog (RRefl expr) []

    else
        case Elm.stepTotal prog expr of
            Just next ->
                Maybe.map2
                    (\s r -> Spec.step prog RTrans [ s, r ])
                    (Spec.step prog (RStepTotal expr) [])
                    (replayReduce (fuel - 1) prog next)
                    |> Maybe.andThen identity

            Nothing ->
                Spec.step prog (RRefl expr) []


{-| Pure LCF replay of one `CertNode` over an array of opaque `Spec.Theorem`s.
Every returned `Theorem` is constructed exclusively by `Spec.step`.
-}
replayNode : Program -> Array Theorem -> CertNode -> Maybe Theorem
replayNode prog table node =
    case node of
        NTrueIntro ->
            Spec.step prog RTrueIntro []

        NAssume p ->
            Spec.step prog (RAssume p) []

        NDischarge p idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RDischarge p) [ t ])

        NModusPonens i j ->
            Maybe.map2 (\a b -> Spec.step prog RModusPonens [ a, b ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NAndIntro i j ->
            Maybe.map2 (\a b -> Spec.step prog RAndIntro [ a, b ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NAndLeft idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog RAndLeft [ t ])

        NAndRight idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog RAndRight [ t ])

        NOrLeft q idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (ROrLeft q) [ t ])

        NOrRight p idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (ROrRight p) [ t ])

        NOrElim d l r ->
            Maybe.map3 (\td tl tr -> Spec.step prog ROrElim [ td, tl, tr ]) (Array.get d table) (Array.get l table) (Array.get r table)
                |> Maybe.andThen identity

        NNotIntro p idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RNotIntro p) [ t ])

        NNotElim n p ->
            Maybe.map2 (\tn tp -> Spec.step prog RNotElim [ tn, tp ]) (Array.get n table) (Array.get p table)
                |> Maybe.andThen identity

        NExFalso q idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RExFalso q) [ t ])

        NRefl e ->
            Spec.step prog (RRefl e) []

        NSym idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog RSym [ t ])

        NTrans i j ->
            Maybe.map2 (\a b -> Spec.step prog RTrans [ a, b ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NCompute fuelL fuelR lhs rhs ->
            if fuelL >= 0 && fuelR >= 0 then
                Maybe.map2
                    (\tL tR ->
                        Spec.step prog RSym [ tR ]
                            |> Maybe.andThen (\tRSym -> Spec.step prog RTrans [ tL, tRSym ])
                    )
                    (replayReduce fuelL prog lhs)
                    (replayReduce fuelR prog rhs)
                    |> Maybe.andThen identity

            else
                Nothing

        NStepTotal e ->
            Spec.step prog (RStepTotal e) []

        NStepRaw e ->
            Spec.step prog (RStepRaw e) []

        NEvalRefl e ->
            Spec.step prog (REvalRefl e) []

        NEvalTrans i j ->
            Maybe.map2 (\a b -> Spec.step prog REvalTrans [ a, b ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NSubst v t i j ->
            Maybe.map2 (\a b -> Spec.step prog (RSubst v t) [ a, b ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NCtorDisj idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog RCtorDisj [ t ])

        NCtorInj f idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RCtorInj f) [ t ])

        NForAllIntro x idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RForAllIntro x) [ t ])

        NForAllElim e idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RForAllElim e) [ t ])

        NExistsIntro e x b idx ->
            Array.get idx table |> Maybe.andThen (\t -> Spec.step prog (RExistsIntro e x b) [ t ])

        NInduct tn vn b cv idxs ->
            lookupAll idxs table |> Maybe.andThen (\ts -> Spec.step prog (RInduct tn vn b cv) ts)

        NNatInduct vn b i j ->
            Maybe.map2 (\tb ts -> Spec.step prog (RNatInduct vn b) [ tb, ts ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NBoolCases e i j ->
            Maybe.map2 (\tt tf -> Spec.step prog (RBoolCases e) [ tt, tf ]) (Array.get i table) (Array.get j table)
                |> Maybe.andThen identity

        NIntAxiom ax ->
            Spec.step prog (RIntAxiom ax) []


{-| Pure LCF replay of a certificate node list producing opaque `Spec.Theorem`s.
-}
replayNodes : Program -> Array Theorem -> List CertNode -> Maybe (Array Theorem)
replayNodes prog table nodes =
    case nodes of
        [] ->
            Just table

        node :: rest ->
            replayNode prog table node
                |> Maybe.andThen (\thm -> replayNodes prog (Array.push thm table) rest)


{-| Pure LCF certificate replay returning an opaque `Spec.Theorem` iff every
node succeeds through `Spec.step` and the final theorem is closed and matches `goal`.
-}
replayCert : Program -> Formula -> Certificate -> Maybe Theorem
replayCert prog goal cert =
    if cert.goal /= goal then
        Nothing

    else
        case replayNodes prog Array.empty cert.nodes of
            Nothing ->
                Nothing

            Just finalTable ->
                case Array.get (Array.length finalTable - 1) finalTable of
                    Just thm ->
                        if List.isEmpty (Spec.assumptionsOf thm) && Spec.conclusionOf thm == goal then
                            Just thm

                        else
                            Nothing

                    Nothing ->
                        Nothing


{-| Boolean LCF acceptance predicate: True iff `replayCert` constructs a closed
opaque `Spec.Theorem` for `goal` strictly via `Spec.step`.
-}
replayAccept : Program -> Formula -> Certificate -> Bool
replayAccept prog goal cert =
    case replayCert prog goal cert of
        Just _ ->
            True

        Nothing ->
            False


{-| Witness translation from a `Check.Certificate` into primitive `Spec.Rule`
steps (expanding every `NCompute` into explicit `RStepTotal` + `RTrans` + `RSym`
steps) so `Spec.replaySteps` can independently produce an opaque `Spec.Theorem`.
-}
expandToSpec : Program -> Certificate -> Maybe (List ( Rule, List Int ))
expandToSpec prog cert =
    expandNodesLoop prog cert.nodes Array.empty [] 0


expandNodesLoop : Program -> List CertNode -> Array Int -> List ( Rule, List Int ) -> Int -> Maybe (List ( Rule, List Int ))
expandNodesLoop prog nodes idxMap specSteps nextIdx =
    case nodes of
        [] ->
            Just (List.reverse specSteps)

        node :: rest ->
            case expandOneNode prog idxMap nextIdx node of
                Nothing ->
                    Nothing

                Just ( added, resultIdx ) ->
                    let
                        newNext =
                            nextIdx + List.length added
                    in
                    expandNodesLoop prog rest (Array.push resultIdx idxMap) (List.reverse added ++ specSteps) newNext


expandOneNode : Program -> Array Int -> Int -> CertNode -> Maybe ( List ( Rule, List Int ), Int )
expandOneNode prog idxMap baseIdx node =
    let
        mapIdx i =
            Array.get i idxMap

        single r prems =
            Just ( [ ( r, prems ) ], baseIdx )
    in
    case node of
        NTrueIntro ->
            single RTrueIntro []

        NAssume p ->
            single (RAssume p) []

        NDischarge p i ->
            mapIdx i |> Maybe.andThen (\si -> single (RDischarge p) [ si ])

        NModusPonens i j ->
            Maybe.map2 (\si sj -> ( [ ( RModusPonens, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NAndIntro i j ->
            Maybe.map2 (\si sj -> ( [ ( RAndIntro, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NAndLeft i ->
            mapIdx i |> Maybe.andThen (\si -> single RAndLeft [ si ])

        NAndRight i ->
            mapIdx i |> Maybe.andThen (\si -> single RAndRight [ si ])

        NOrLeft q i ->
            mapIdx i |> Maybe.andThen (\si -> single (ROrLeft q) [ si ])

        NOrRight p i ->
            mapIdx i |> Maybe.andThen (\si -> single (ROrRight p) [ si ])

        NOrElim i j k ->
            Maybe.map3 (\si sj sk -> ( [ ( ROrElim, [ si, sj, sk ] ) ], baseIdx )) (mapIdx i) (mapIdx j) (mapIdx k)

        NNotIntro p i ->
            mapIdx i |> Maybe.andThen (\si -> single (RNotIntro p) [ si ])

        NNotElim i j ->
            Maybe.map2 (\si sj -> ( [ ( RNotElim, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NExFalso q i ->
            mapIdx i |> Maybe.andThen (\si -> single (RExFalso q) [ si ])

        NRefl e ->
            single (RRefl e) []

        NSym i ->
            mapIdx i |> Maybe.andThen (\si -> single RSym [ si ])

        NTrans i j ->
            Maybe.map2 (\si sj -> ( [ ( RTrans, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NCompute fuelL fuelR lhs rhs ->
            if fuelL < 0 || fuelR < 0 then
                Nothing

            else
                let
                    ( lSteps, lIdx, lEnd ) =
                        expandReduceChain prog fuelL lhs baseIdx

                    ( rSteps, rIdx, rEnd ) =
                        expandReduceChain prog fuelR rhs (baseIdx + List.length lSteps)
                in
                if lEnd /= rEnd then
                    Nothing

                else
                    let
                        symIdx =
                            baseIdx + List.length lSteps + List.length rSteps

                        transIdx =
                            symIdx + 1
                    in
                    Just
                        ( lSteps ++ rSteps ++ [ ( RSym, [ rIdx ] ), ( RTrans, [ lIdx, symIdx ] ) ]
                        , transIdx
                        )

        NStepTotal e ->
            single (RStepTotal e) []

        NStepRaw e ->
            single (RStepRaw e) []

        NEvalRefl e ->
            single (REvalRefl e) []

        NEvalTrans i j ->
            Maybe.map2 (\si sj -> ( [ ( REvalTrans, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NSubst v t i j ->
            Maybe.map2 (\si sj -> ( [ ( RSubst v t, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NCtorDisj i ->
            mapIdx i |> Maybe.andThen (\si -> single RCtorDisj [ si ])

        NCtorInj f i ->
            mapIdx i |> Maybe.andThen (\si -> single (RCtorInj f) [ si ])

        NForAllIntro x i ->
            mapIdx i |> Maybe.andThen (\si -> single (RForAllIntro x) [ si ])

        NForAllElim e i ->
            mapIdx i |> Maybe.andThen (\si -> single (RForAllElim e) [ si ])

        NExistsIntro e x b i ->
            mapIdx i |> Maybe.andThen (\si -> single (RExistsIntro e x b) [ si ])

        NInduct tn vn b cv idxs ->
            lookupAll idxs idxMap |> Maybe.andThen (\sIdxs -> single (RInduct tn vn b cv) sIdxs)

        NNatInduct vn b i j ->
            Maybe.map2 (\si sj -> ( [ ( RNatInduct vn b, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NBoolCases e i j ->
            Maybe.map2 (\si sj -> ( [ ( RBoolCases e, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NIntAxiom ax ->
            single (RIntAxiom ax) []


expandReduceChain : Program -> Int -> Expr -> Int -> ( List ( Rule, List Int ), Int, Expr )
expandReduceChain prog fuel startExpr startIdx =
    expandReduceLoop prog fuel startExpr startIdx [ ( RRefl startExpr, [] ) ] startIdx


expandReduceLoop : Program -> Int -> Expr -> Int -> List ( Rule, List Int ) -> Int -> ( List ( Rule, List Int ), Int, Expr )
expandReduceLoop prog remaining cur startIdx steps curEqIdx =
    if remaining <= 0 then
        ( List.reverse steps, curEqIdx, cur )

    else
        case Elm.stepTotal prog cur of
            Nothing ->
                ( List.reverse steps, curEqIdx, cur )

            Just next ->
                let
                    stepIdx =
                        startIdx + List.length steps

                    transIdx =
                        stepIdx + 1
                in
                expandReduceLoop prog
                    (remaining - 1)
                    next
                    startIdx
                    (( RTrans, [ curEqIdx, stepIdx ] ) :: ( RStepTotal cur, [] ) :: steps)
                    transIdx


dedup : List Formula -> List Formula
dedup xs =
    List.foldr
        (\x acc ->
            if List.member x acc then
                acc

            else
                x :: acc
        )
        []
        xs


lookupAll : List Int -> Array a -> Maybe (List a)
lookupAll idxs arr =
    case idxs of
        [] ->
            Just []

        i :: rest ->
            Array.get i arr
                |> Maybe.andThen (\x -> lookupAll rest arr |> Maybe.map (\xs -> x :: xs))


getAt : Int -> List a -> Maybe a
getAt n xs =
    if n < 0 then
        Nothing

    else
        case xs of
            [] ->
                Nothing

            x :: rest ->
                if n == 0 then
                    Just x

                else
                    getAt (n - 1) rest
