module Prover.Build exposing (Builder, ProofCtx, RecursiveCall(..), dedupStrings, emitChecked, emitEvalChain, emptyCtx, extend, findHyp, firstJust, foldResult, freshIdent, inductionBinder, maybeOrElse, reduceToNormal, reduceToValue, resultOrElse, runGoalProof, spliceLemma, tryFirstCandidate, trySequence, unrollApp)

{-| Build a checked certificate DAG. Preserve node identities through
transitive lemma imports so a shared dependency is replayed once.
-}

import Array exposing (Array)
import Dict exposing (Dict)
import Prover.Check as Check exposing (CertNode(..), Fact)
import Prover.Elm as Elm exposing (Binder, Expr(..), Sort(..))
import Prover.Spec as Spec exposing (Formula(..))
import Prover.Typing as Typing
import Prover.Verification exposing (ClosedProof, Draft, Origins, ProofError(..), details, qualified)
import Set exposing (Set)


type alias Builder =
    { prog : Spec.Environment
    , nodes : List CertNode
    , facts : Array Fact
    , lemmaCache : Dict String Int
    , imports : Dict ( String, Int ) Int
    , origins : Origins
    }


type RecursiveCall
    = At (List Expr) Int
    | InContainer String Formula


type alias ProofCtx =
    { prog : Spec.Environment
    , lemmas : Dict String ClosedProof
    , hyps : List ( Formula, Int )
    , paramTypes : Typing.Context
    , selfName : String
    , selfParams : List String
    , recursive : List RecursiveCall
    , decided : Set String
    , witnessBudget : Int
    }


inductionBinder : ProofCtx -> String -> String -> Formula -> Binder
inductionBinder ctx name var body =
    let
        inferred =
            Spec.checkFormulaIn ctx.prog [ ctx.paramTypes ] body
                |> Result.withDefault Dict.empty
                |> Dict.map (\_ -> Typing.releaseVariables)

        fallback =
            case Dict.get name (Spec.program ctx.prog).types |> Maybe.andThen (.ctors >> List.head) of
                Just ctor ->
                    Dict.get ctor.name (Dict.union (Spec.program ctx.prog).constructors Typing.constructors)
                        |> Maybe.map Typing.result
                        |> Maybe.withDefault (Named name [])

                Nothing ->
                    Named name []

        sort =
            Dict.get var (Dict.union ctx.paramTypes inferred)
                |> Maybe.andThen
                    (\t ->
                        if Typing.typeName t == name then
                            Just t

                        else
                            Nothing
                    )
                |> Maybe.withDefault fallback
    in
    Binder var sort


{-| Keep the identity of every node in a transitive import. A diamond of
lemma uses contributes each original node once, even when two imports have
different local indices for their shared dependency.
-}
spliceLemma : ClosedProof -> Builder -> Result ProofError ( Int, Builder )
spliceLemma proof initial =
    let
        lemma =
            details proof

        fullName =
            qualified lemma.source

        go nodes indices b last =
            case nodes of
                [] ->
                    case last of
                        Just idx ->
                            Ok ( idx, b )

                        Nothing ->
                            Err (Failure ("Empty lemma certificate: " ++ fullName))

                node :: rest ->
                    let
                        index =
                            Array.length indices

                        origin =
                            Dict.get index lemma.origins |> Maybe.withDefault ( fullName, index )

                        remap i =
                            Array.get i indices |> Maybe.withDefault -1
                    in
                    case Dict.get origin b.imports of
                        Just old ->
                            go rest (Array.push old indices) b (Just old)

                        Nothing ->
                            case emitChecked (mapCertNode remap node) b of
                                Err e ->
                                    Err e

                                Ok ( idx, next ) ->
                                    go rest
                                        (Array.push idx indices)
                                        { next | imports = Dict.insert origin idx next.imports, origins = Dict.insert idx origin next.origins }
                                        (Just idx)
    in
    case Dict.get fullName initial.lemmaCache of
        Just old ->
            Ok ( old, initial )

        Nothing ->
            go lemma.certificate.nodes Array.empty initial Nothing
                |> Result.map (\( i, b ) -> ( i, { b | lemmaCache = Dict.insert fullName i b.lemmaCache } ))


mapCertNode : (Int -> Int) -> CertNode -> CertNode
mapCertNode s node =
    case node of
        NTrueIntro ->
            NTrueIntro

        NAssume p ->
            NAssume p

        NDischarge p i ->
            NDischarge p (s i)

        NModusPonens i j ->
            NModusPonens (s i) (s j)

        NAndIntro i j ->
            NAndIntro (s i) (s j)

        NAndLeft i ->
            NAndLeft (s i)

        NAndRight i ->
            NAndRight (s i)

        NOrLeft q i ->
            NOrLeft q (s i)

        NOrRight p i ->
            NOrRight p (s i)

        NOrElim i j k ->
            NOrElim (s i) (s j) (s k)

        NNotIntro p i ->
            NNotIntro p (s i)

        NNotElim i j ->
            NNotElim (s i) (s j)

        NExFalso q i ->
            NExFalso q (s i)

        NRefl e ->
            NRefl e

        NSym i ->
            NSym (s i)

        NTrans i j ->
            NTrans (s i) (s j)

        NCompute fl fr l r ->
            NCompute fl fr l r

        NStepTotal e ->
            NStepTotal e

        NDelta e ->
            NDelta e

        NStepRaw e ->
            NStepRaw e

        NEvalRefl e ->
            NEvalRefl e

        NEvalTrans i j ->
            NEvalTrans (s i) (s j)

        NFinish i ->
            NFinish (s i)

        NSubst v t i j ->
            NSubst v t (s i) (s j)

        NCtorDisj i ->
            NCtorDisj (s i)

        NCtorInj f i ->
            NCtorInj f (s i)

        NForAllIntro x i ->
            NForAllIntro x (s i)

        NForAllElim e i ->
            NForAllElim e (s i)

        NExistsIntro e x b i ->
            NExistsIntro e x b (s i)

        NInduct tn vn b cv idxs ->
            NInduct tn vn b cv (List.map s idxs)

        NNatInduct vn b i j ->
            NNatInduct vn b (s i) (s j)

        NBoolCases e i j ->
            NBoolCases e (s i) (s j)

        NIntAxiom ax ->
            NIntAxiom ax


{-| A conjunct is available to tactics only after projection of the
actual proof. Retain the complete hypothesis for exact use and discharge.
-}
extend : ProofCtx -> Formula -> Int -> Builder -> Result ProofError ( ProofCtx, Builder )
extend ctx formula idx b =
    let
        local =
            { ctx | hyps = ( formula, idx ) :: ctx.hyps }
    in
    case formula of
        FAnd left right ->
            emitChecked (NAndLeft idx) b
                |> Result.andThen (\( i, next ) -> extend local left i next)
                |> Result.andThen
                    (\( more, next ) ->
                        emitChecked (NAndRight idx) next
                            |> Result.andThen (\( j, out ) -> extend more right j out)
                    )

        _ ->
            Ok ( local, b )


resultOrElse : (() -> Result e a) -> Result e a -> Result e a
resultOrElse fallback res =
    case res of
        Ok _ ->
            res

        Err _ ->
            fallback ()


emptyBuilder : Spec.Environment -> Builder
emptyBuilder prog =
    { prog = prog
    , nodes = []
    , facts = Array.empty
    , lemmaCache = Dict.empty
    , imports = Dict.empty
    , origins = Dict.empty
    }


emptyCtx : Spec.Environment -> ProofCtx
emptyCtx prog =
    { prog = prog
    , lemmas = Dict.empty
    , hyps = []
    , paramTypes = Dict.empty
    , selfName = ""
    , selfParams = []
    , recursive = []
    , decided = Set.empty
    , witnessBudget = 4096
    }


runGoalProof : Spec.Environment -> Formula -> (Builder -> Result ProofError ( Int, Builder )) -> Result ProofError Draft
runGoalProof prog goal runner =
    runner (emptyBuilder prog)
        |> Result.map (\( last, b ) -> Draft { goal = goal, nodes = List.take (last + 1) (List.reverse b.nodes) } b.origins)


emitChecked : CertNode -> Builder -> Result ProofError ( Int, Builder )
emitChecked node b =
    case Check.checkNode b.prog b.facts node of
        Nothing ->
            let
                rejected =
                    Err (Failure ("Kernel rejected node " ++ String.fromInt (Array.length b.facts) ++ " (" ++ Check.describeNode node ++ ")"))
            in
            case node of
                NIntAxiom ax ->
                    if Spec.orderPreserved (Spec.program b.prog) ax then
                        rejected

                    else
                        Err (Failure "Could not prove the additions preserve signed order. An intermediate sum may overflow.")

                _ ->
                    rejected

        Just fact ->
            let
                idx =
                    Array.length b.facts
            in
            Ok
                ( idx
                , { b
                    | nodes = node :: b.nodes
                    , facts = Array.push fact b.facts
                  }
                )


emitEvalChain : Int -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitEvalChain maxFuel start target b0 =
    if not (Elm.isValue (Spec.program b0.prog) target) then
        Err (Failure "Evaluation requires a final value")

    else if start == target then
        emitChecked (NEvalRefl start) b0
            |> Result.andThen (\( i, b ) -> emitChecked (NFinish i) b)

    else
        let
            go remaining cur curIdx bAcc =
                if cur == target then
                    emitChecked (NFinish curIdx) bAcc

                else if remaining <= 0 then
                    Err (Failure ("Evaluation did not reach `" ++ Elm.exprToString target ++ "` within fuel (stopped at `" ++ Elm.exprToString cur ++ "`)"))

                else
                    case Check.boundedStep Elm.stepRaw bAcc.prog cur of
                        Nothing ->
                            Err (Failure ("Evaluation got stuck at `" ++ Elm.exprToString cur ++ "` instead of `" ++ Elm.exprToString target ++ "`"))

                        Just next ->
                            case
                                emitChecked (NStepRaw cur) bAcc
                                    |> Result.andThen (\( stepIdx, b1 ) -> emitChecked (NEvalTrans curIdx stepIdx) b1)
                            of
                                Err error ->
                                    Err error

                                Ok ( nextIdx, b2 ) ->
                                    go (remaining - 1) next nextIdx b2
        in
        emitChecked (NEvalRefl start) b0
            |> Result.andThen (\( r0, b1 ) -> go maxFuel start r0 b1)


reduceToNormal : Spec.Environment -> Int -> Expr -> ( Int, Expr )
reduceToNormal prog maxFuel expr =
    let
        go used cur =
            if used >= maxFuel then
                ( used, cur )

            else
                case Check.boundedStep Elm.stepTotal prog cur of
                    Nothing ->
                        ( used, cur )

                    Just next ->
                        go (used + 1) next
    in
    go 0 expr


reduceToValue : Spec.Environment -> Int -> Expr -> ( Int, Expr )
reduceToValue prog maxFuel expr =
    let
        go used cur =
            if Elm.isValue (Spec.program prog) cur || used >= maxFuel then
                ( used, cur )

            else
                case Check.boundedStep Elm.stepTotal prog cur of
                    Nothing ->
                        ( used, cur )

                    Just next ->
                        go (used + 1) next
    in
    go 0 expr


unrollApp : Expr -> ( Expr, List Expr )
unrollApp expr =
    let
        go e acc =
            case e of
                EApp f a ->
                    go f (a :: acc)

                _ ->
                    ( e, acc )
    in
    go expr []


findHyp : Formula -> List ( Formula, Int ) -> Maybe Int
findHyp target hyps =
    case hyps of
        [] ->
            Nothing

        ( f, idx ) :: rest ->
            if f == target then
                Just idx

            else
                findHyp target rest


{-| Traverse in source order, stopping at the first failed transition.
Keep the recursive call outside Result.andThen so Elm can make it a loop.
-}
foldResult : (a -> b -> Result e b) -> b -> List a -> Result e b
foldResult step initial items =
    case items of
        [] ->
            Ok initial

        item :: rest ->
            case step item initial of
                Err error ->
                    Err error

                Ok next ->
                    foldResult step next rest


trySequence : List (() -> Result ProofError a) -> Result ProofError a
trySequence attempts =
    let
        go remaining lastErr =
            case remaining of
                [] ->
                    Err lastErr

                fn :: rest ->
                    case fn () of
                        Ok val ->
                            Ok val

                        Err (HoleError g hs) ->
                            Err (HoleError g hs)

                        Err err ->
                            go rest err
    in
    go attempts (Failure "All proof tactics failed")


tryFirstCandidate : (a -> Result ProofError b) -> List a -> ProofError -> Result ProofError b
tryFirstCandidate fn items defaultErr =
    case items of
        [] ->
            Err defaultErr

        x :: rest ->
            case fn x of
                Ok val ->
                    Ok val

                Err (HoleError g hs) ->
                    Err (HoleError g hs)

                Err _ ->
                    tryFirstCandidate fn rest defaultErr


freshIdent : Set String -> String -> String
freshIdent avoid base =
    let
        go n =
            let
                cand =
                    base ++ "_" ++ String.fromInt n
            in
            if Set.member cand avoid then
                go (n + 1)

            else
                cand
    in
    if Set.member base avoid then
        go 1

    else
        base


dedupStrings : List String -> List String
dedupStrings xs =
    let
        keep x ( seen, rev ) =
            if Set.member x seen then
                ( seen, rev )

            else
                ( Set.insert x seen, x :: rev )
    in
    List.foldr keep ( Set.empty, [] ) xs |> Tuple.second


maybeOrElse : (() -> Maybe a) -> Maybe a -> Maybe a
maybeOrElse fallback m =
    case m of
        Just _ ->
            m

        Nothing ->
            fallback ()


firstJust : (a -> Maybe b) -> List a -> Maybe b
firstJust fn xs =
    case xs of
        [] ->
            Nothing

        x :: rest ->
            case fn x of
                Just y ->
                    Just y

                Nothing ->
                    firstJust fn rest
