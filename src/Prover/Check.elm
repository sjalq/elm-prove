module Prover.Check exposing
    ( CertNode(..)
    , Certificate
    , Fact
    , Trace
    , accept
    , boundedStep
    , checkNode
    , computeExpansion
    , describeNode
    , expandFold
    , expandNodesLoop
    , expandOneNode
    , expandReduceChain
    , expandReduceLoop
    , expandStep
    , expandToSpec
    , expandUsing
    , factsOf
    , foldNodes
    , lookupAll
    , reduce
    , reductionSteps
    , replayAccept
    , replayCert
    , replayNode
    , replayNodes
    , replayReduce
    , single
    , theoremFact
    , theoremSummary
    , ticks
    )

{-| A certificate is a compressed proof program. The only facts a node
may consume are opaque kernel theorems. Both incremental elaboration and
whole-certificate validation use the same expansion into primitive rules.
-}

import Array exposing (Array)
import Prover.Elm as Elm exposing (Binder, Expr(..), Program)
import Prover.Spec as Spec exposing (Environment, Formula(..), IntAxiom, Rule(..), Theorem)


type alias Fact =
    Theorem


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
    | NDelta Expr
    | NEvalRefl Expr
    | NEvalTrans Int Int
    | NFinish Int
    | NSubst String Formula Int Int
    | NCtorDisj Int
    | NCtorInj Int Int
    | NForAllIntro Binder Int
    | NForAllElim Expr Int
    | NExistsIntro Expr Binder Formula Int
    | NInduct String Binder Formula (List ( String, List String )) (List Int)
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
reduce : Int -> Environment -> Expr -> Expr
reduce fuel prog expr =
    let
        ( _, _, end ) =
            expandReduceChain prog fuel expr 0
    in
    end


reductionSteps : Int -> Environment -> Expr -> List ( Rule, List Int )
reductionSteps fuel prog expr =
    let
        ( steps, _, _ ) =
            expandReduceChain prog fuel expr 0
    in
    steps


{-| Since facts retain their proofs, there is no unchecked conversion from
a pair of formulas to a theorem, or implicit change of program.
-}
theoremFact : Theorem -> Fact
theoremFact thm =
    thm


theoremSummary : Theorem -> ( Program, List Formula, Formula )
theoremSummary thm =
    ( Spec.programOf thm, Spec.assumptionsOf thm, Spec.conclusionOf thm )


factsOf : Array Theorem -> Array Fact
factsOf thms =
    thms


checkNode : Environment -> Array Fact -> CertNode -> Maybe Fact
checkNode prog table node =
    replayNode prog table node


replayNode : Environment -> Array Theorem -> CertNode -> Maybe Theorem
replayNode prog table node =
    let
        base =
            Array.length table

        lookup i =
            if i < 0 || i >= base then
                Nothing

            else
                Just i
    in
    case expandUsing prog lookup base node of
        Nothing ->
            Nothing

        Just ( added, _ ) ->
            Spec.replayStepsLoop prog added table Nothing


replayReduce : Int -> Environment -> Expr -> Maybe Theorem
replayReduce fuel prog expr =
    if Elm.validFuel fuel then
        Spec.prove prog (Spec.FEq expr (reduce fuel prog expr)) (reductionSteps fuel prog expr)

    else
        Nothing


foldNodes : Environment -> Array Fact -> List CertNode -> Maybe (Array Fact)
foldNodes prog table nodes =
    replayNodes prog table nodes


replayNodes : Environment -> Array Theorem -> List CertNode -> Maybe (Array Theorem)
replayNodes prog table nodes =
    case nodes of
        [] ->
            Just table

        node :: rest ->
            case replayNode prog table node of
                Just thm ->
                    replayNodes prog (Array.push thm table) rest

                Nothing ->
                    Nothing


replayCert : Environment -> Formula -> Certificate -> Maybe Theorem
replayCert prog goal cert =
    if cert.goal /= goal then
        Nothing

    else
        expandToSpec prog cert |> Maybe.andThen (Spec.prove prog goal)


replayAccept : Environment -> Formula -> Certificate -> Bool
replayAccept prog goal cert =
    case replayCert prog goal cert of
        Just _ ->
            True

        Nothing ->
            False


{-| The acceptance path itself runs the expanded proof through the LCF
kernel. An invalid expansion supplies no derivation. No erased table or
producer verdict can cause acceptance.
-}
accept : Environment -> Formula -> Certificate -> Bool
accept prog goal cert =
    if cert.goal /= goal then
        False

    else
        -- fallback-ok: Failed expansion denotes the empty trace, which derives nothing.
        Spec.derives prog goal (Maybe.withDefault [] (expandToSpec prog cert))


type alias Trace =
    { indices : Array Int
    , reversed : List ( Rule, List Int )
    , next : Int
    }


expandToSpec : Environment -> Certificate -> Maybe (List ( Rule, List Int ))
expandToSpec prog cert =
    expandNodesLoop prog cert.nodes Array.empty [] 0


expandNodesLoop : Environment -> List CertNode -> Array Int -> List ( Rule, List Int ) -> Int -> Maybe (List ( Rule, List Int ))
expandNodesLoop prog nodes idxMap specSteps nextIdx =
    expandFold prog nodes (Just { indices = idxMap, reversed = specSteps, next = nextIdx })
        |> Maybe.map (\trace -> List.reverse trace.reversed)


expandFold : Environment -> List CertNode -> Maybe Trace -> Maybe Trace
expandFold prog nodes state =
    case nodes of
        [] ->
            state

        node :: rest ->
            expandFold prog rest (expandStep prog node state)


expandStep : Environment -> CertNode -> Maybe Trace -> Maybe Trace
expandStep prog node state =
    case state of
        Nothing ->
            Nothing

        Just trace ->
            case expandOneNode prog trace.indices trace.next node of
                Nothing ->
                    Nothing

                Just ( added, resultIdx ) ->
                    let
                        next =
                            trace.next + List.length added
                    in
                    if next > 1048576 || resultIdx /= next - 1 then
                        Nothing

                    else
                        Just
                            { indices = Array.push resultIdx trace.indices
                            , reversed = List.reverse added ++ trace.reversed
                            , next = next
                            }


expandOneNode : Environment -> Array Int -> Int -> CertNode -> Maybe ( List ( Rule, List Int ), Int )
expandOneNode prog idxMap baseIdx node =
    expandUsing prog (\i -> Array.get i idxMap) baseIdx node


single : Int -> Rule -> List Int -> Maybe ( List ( Rule, List Int ), Int )
single baseIdx rule premises =
    Just ( [ ( rule, premises ) ], baseIdx )


expandUsing : Environment -> (Int -> Maybe Int) -> Int -> CertNode -> Maybe ( List ( Rule, List Int ), Int )
expandUsing prog mapIdx baseIdx node =
    case node of
        NTrueIntro ->
            single baseIdx RTrueIntro []

        NAssume p ->
            single baseIdx (RAssume p) []

        NDischarge p i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RDischarge p) [ si ])

        NModusPonens i j ->
            Maybe.map2 (\si sj -> ( [ ( RModusPonens, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NAndIntro i j ->
            Maybe.map2 (\si sj -> ( [ ( RAndIntro, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NAndLeft i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx RAndLeft [ si ])

        NAndRight i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx RAndRight [ si ])

        NOrLeft q i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (ROrLeft q) [ si ])

        NOrRight p i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (ROrRight p) [ si ])

        NOrElim i j k ->
            Maybe.map3 (\si sj sk -> ( [ ( ROrElim, [ si, sj, sk ] ) ], baseIdx )) (mapIdx i) (mapIdx j) (mapIdx k)

        NNotIntro p i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RNotIntro p) [ si ])

        NNotElim i j ->
            Maybe.map2 (\si sj -> ( [ ( RNotElim, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NExFalso q i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RExFalso q) [ si ])

        NRefl e ->
            single baseIdx (RRefl e) []

        NSym i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx RSym [ si ])

        NTrans i j ->
            Maybe.map2 (\si sj -> ( [ ( RTrans, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NCompute fuelL fuelR lhs rhs ->
            if not (Elm.validFuel fuelL && Elm.validFuel fuelR) then
                Nothing

            else
                computeExpansion prog baseIdx fuelL fuelR lhs rhs

        NDelta e ->
            single baseIdx (RDelta e) []

        NStepTotal e ->
            single baseIdx (RStepTotal e) []

        NStepRaw e ->
            single baseIdx (RStepRaw e) []

        NEvalRefl e ->
            single baseIdx (REvalRefl e) []

        NEvalTrans i j ->
            Maybe.map2 (\si sj -> ( [ ( REvalTrans, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NFinish i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx RFinish [ si ])

        NSubst v t i j ->
            Maybe.map2 (\si sj -> ( [ ( RSubst v t, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NCtorDisj i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx RCtorDisj [ si ])

        NCtorInj f i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RCtorInj f) [ si ])

        NForAllIntro x i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RForAllIntro x) [ si ])

        NForAllElim e i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RForAllElim e) [ si ])

        NExistsIntro e x b i ->
            mapIdx i |> Maybe.andThen (\si -> single baseIdx (RExistsIntro e x b) [ si ])

        NInduct tn vn b cv idxs ->
            lookupAll mapIdx idxs |> Maybe.andThen (\sIdxs -> single baseIdx (RInduct tn vn b cv) sIdxs)

        NNatInduct vn b i j ->
            Maybe.map2 (\si sj -> ( [ ( RNatInduct vn b, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NBoolCases e i j ->
            Maybe.map2 (\si sj -> ( [ ( RBoolCases e, [ si, sj ] ) ], baseIdx )) (mapIdx i) (mapIdx j)

        NIntAxiom ax ->
            single baseIdx (RIntAxiom ax) []


computeExpansion : Environment -> Int -> Int -> Int -> Expr -> Expr -> Maybe ( List ( Rule, List Int ), Int )
computeExpansion prog baseIdx fuelL fuelR lhs rhs =
    let
        ( lSteps, lIdx, lEnd ) =
            expandReduceChain prog fuelL lhs baseIdx

        ( rSteps, rIdx, rEnd ) =
            expandReduceChain prog fuelR rhs (baseIdx + List.length lSteps)
    in
    if not (Elm.equivalent lEnd rEnd) then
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


{-| Materialize a finite schedule only after validating fuel. The numeric
recursion has an explicit termination certificate. The reducer itself now
recurses on a structural subterm rather than trusting the totality of any
of the (possibly partial) operations invoked during one transition.
-}
ticks : Int -> List () -> List ()
ticks remaining acc =
    if remaining <= 0 then
        acc

    else
        ticks (remaining - 1) (() :: acc)


{-| All proof construction and expansion stops before exposing an oversized
reduct to equality, printing or another transition. Substitution can share
a small graph whose unfolded term already exceeds the limit.
-}
boundedStep : (Program -> Expr -> Maybe Expr) -> Environment -> Expr -> Maybe Expr
boundedStep step env current =
    if Elm.withinTermBudget current then
        case step (Spec.program env) current of
            Just next ->
                if Elm.withinTermBudget next then
                    Just next

                else
                    Nothing

            Nothing ->
                Nothing

    else
        Nothing


expandReduceChain : Environment -> Int -> Expr -> Int -> ( List ( Rule, List Int ), Int, Expr )
expandReduceChain prog fuel startExpr startIdx =
    let
        initial =
            [ ( RRefl startExpr, [] ) ]
    in
    if fuel <= 0 || not (Elm.validFuel fuel) || boundedStep Elm.stepTotal prog startExpr == Nothing then
        ( initial, startIdx, startExpr )

    else
        expandReduceLoop prog (ticks fuel []) startExpr initial startIdx


expandReduceLoop : Environment -> List () -> Expr -> List ( Rule, List Int ) -> Int -> ( List ( Rule, List Int ), Int, Expr )
expandReduceLoop prog schedule cur steps curEqIdx =
    case schedule of
        [] ->
            ( List.reverse steps, curEqIdx, cur )

        _ :: rest ->
            case boundedStep Elm.stepTotal prog cur of
                Nothing ->
                    ( List.reverse steps, curEqIdx, cur )

                Just next ->
                    let
                        stepIdx =
                            curEqIdx + 1
                    in
                    expandReduceLoop prog
                        rest
                        next
                        (( RTrans, [ curEqIdx, stepIdx ] ) :: ( RStepTotal cur, [] ) :: steps)
                        (stepIdx + 1)


lookupAll : (Int -> Maybe Int) -> List Int -> Maybe (List Int)
lookupAll lookup indices =
    List.foldr (\i acc -> Maybe.map2 (::) (lookup i) acc) (Just []) indices


describeNode : CertNode -> String
describeNode node =
    case node of
        NTrueIntro ->
            "NTrueIntro"

        NAssume _ ->
            "NAssume"

        NDischarge _ _ ->
            "NDischarge"

        NModusPonens _ _ ->
            "NModusPonens"

        NAndIntro _ _ ->
            "NAndIntro"

        NAndLeft _ ->
            "NAndLeft"

        NAndRight _ ->
            "NAndRight"

        NOrLeft _ _ ->
            "NOrLeft"

        NOrRight _ _ ->
            "NOrRight"

        NOrElim _ _ _ ->
            "NOrElim"

        NNotIntro _ _ ->
            "NNotIntro"

        NNotElim _ _ ->
            "NNotElim"

        NExFalso _ _ ->
            "NExFalso"

        NRefl _ ->
            "NRefl"

        NSym _ ->
            "NSym"

        NTrans _ _ ->
            "NTrans"

        NCompute _ _ _ _ ->
            "NCompute"

        NStepTotal _ ->
            "NStepTotal"

        NDelta _ ->
            "NDelta"

        NStepRaw _ ->
            "NStepRaw"

        NEvalRefl _ ->
            "NEvalRefl"

        NEvalTrans _ _ ->
            "NEvalTrans"

        NFinish _ ->
            "NFinish"

        NSubst _ _ _ _ ->
            "NSubst"

        NCtorDisj _ ->
            "NCtorDisj"

        NCtorInj _ _ ->
            "NCtorInj"

        NForAllIntro _ _ ->
            "NForAllIntro"

        NForAllElim _ _ ->
            "NForAllElim"

        NExistsIntro _ _ _ _ ->
            "NExistsIntro"

        NInduct _ _ _ _ _ ->
            "NInduct"

        NNatInduct _ _ _ _ ->
            "NNatInduct"

        NBoolCases _ _ _ ->
            "NBoolCases"

        NIntAxiom _ ->
            "NIntAxiom"
