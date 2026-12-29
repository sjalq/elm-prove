module Prover.Search exposing (convert, emitContradiction, proveByCompute, proveByStructuralInduct, proveFormulaAuto)

{-| Bounded search for proof terms. All successful paths emit checked nodes.
-}

import Array
import Dict
import Prover.Arithmetic exposing (emitOmega)
import Prover.Build exposing (Builder, ProofCtx, dedupStrings, emitChecked, emitEvalChain, extend, findHyp, firstJust, foldResult, freshIdent, inductionBinder, maybeOrElse, reduceToNormal, resultOrElse, tryFirstCandidate, trySequence)
import Prover.Check as Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Binder, Expr(..), Pattern(..), PrimOp(..), Program)
import Prover.Rewrite exposing (Source(..), containsExpr, emitComputeEq, emitSimplifySelfEqs, findAddSubSubterm, findSelfEqSubterm, replaceExprInExpr, rewriteAll)
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..))
import Prover.Typing as Typing
import Prover.Verification exposing (ProofError(..))
import Set


witnesses : ProofCtx -> Binder -> Formula -> List Expr
witnesses ctx x body =
    let
        terms formula =
            case formula of
                FEq a b ->
                    [ a, b ]

                _ ->
                    []

        add term ( seen, rev ) =
            let
                key =
                    Elm.structuralKey term
            in
            if Set.member key seen || not (Elm.isValue (Spec.program ctx.prog) term) || Set.member x.name (Elm.freeVars term) then
                ( seen, rev )

            else
                case Typing.check (Spec.program ctx.prog) ctx.paramTypes term x.sort of
                    Err _ ->
                        ( seen, rev )

                    Ok _ ->
                        ( Set.insert key seen, term :: rev )

        constants =
            [ EInt 0, EInt 1, EBool True, EBool False, ECtor "[]" [], ECtor "Nothing" [], EUnit, EString "", EChar 'a' ]

        constructors =
            Dict.get (Typing.typeName x.sort) (Spec.program ctx.prog).types
                |> Maybe.map (.ctors >> List.filter (\c -> c.arity == 0) >> List.map (\c -> ECtor c.name []))
                |> Maybe.withDefault []

        candidates =
            terms body ++ constants ++ constructors ++ List.map EVar (Dict.keys ctx.paramTypes) ++ List.concatMap (Tuple.first >> terms) ctx.hyps

        distinct =
            List.foldl add ( Set.empty, [] ) candidates |> Tuple.second |> List.reverse
    in
    if Set.member x.name (Spec.formulaFreeVars body) then
        distinct

    else
        List.take 1 distinct


proveFormulaAuto : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveFormulaAuto depth ctx goal b0 =
    case findHyp goal ctx.hyps of
        Just idx ->
            Ok ( idx, b0 )

        Nothing ->
            case goal of
                FTrue ->
                    emitChecked NTrueIntro b0

                FImplies p q ->
                    emitChecked (NAssume p) b0
                        |> Result.andThen
                            (\( hIdx, b1 ) ->
                                extend ctx p hIdx b1
                                    |> Result.andThen (\( local, out ) -> proveFormulaAuto depth local q out)
                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                            )

                FForAll x body ->
                    -- Check if an alpha-equivalent `FForAll y yBody` is already in `ctx.hyps`!
                    case
                        firstJust
                            (\( hf, hIdx ) ->
                                case hf of
                                    FForAll y yBody ->
                                        if Spec.substFormula y.name (EVar x.name) yBody == body then
                                            Just hIdx

                                        else
                                            Nothing

                                    _ ->
                                        Nothing
                            )
                            ctx.hyps
                    of
                        Just hIdx ->
                            emitChecked (NForAllElim (EVar x.name) hIdx) b0
                                |> Result.andThen (\( eIdx, b1 ) -> emitChecked (NForAllIntro x eIdx) b1)

                        Nothing ->
                            proveFormulaAuto depth { ctx | paramTypes = Dict.insert x.name x.sort ctx.paramTypes } body b0
                                |> Result.andThen (\( bIdx, b1 ) -> emitChecked (NForAllIntro x bIdx) b1)

                FExists x body ->
                    let
                        options =
                            witnesses ctx x body |> List.take ctx.witnessBudget

                        count =
                            List.length options

                        -- Split the remaining search work across alternatives,
                        -- so failed subtrees cannot each spend the whole budget.
                        inner =
                            { ctx | witnessBudget = (ctx.witnessBudget - count) // max 1 count }
                    in
                    tryFirstCandidate
                        (\w ->
                            proveFormulaAuto depth inner (Spec.substFormula x.name w body) b0
                                |> Result.andThen (\( i, b ) -> emitChecked (NExistsIntro w x body i) b)
                        )
                        options
                        (Failure ("Could not find existential witness for: " ++ Spec.formulaToString goal))

                FAnd p q ->
                    proveFormulaAuto depth ctx p b0
                        |> Result.andThen
                            (\( pIdx, b1 ) ->
                                proveFormulaAuto depth ctx q b1
                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NAndIntro pIdx qIdx) b2)
                            )

                FNot p ->
                    emitChecked (NAssume p) b0
                        |> Result.andThen
                            (\( hIdx, b1 ) ->
                                extend ctx p hIdx b1
                                    |> Result.andThen (\( local, out ) -> emitContradiction local FFalse out)
                                    |> Result.andThen (\( fIdx, b2 ) -> emitChecked (NDischarge p fIdx) b2)
                                    |> Result.andThen (\( impIdx, b3 ) -> emitChecked (NNotIntro p impIdx) b3)
                            )

                FOr p q ->
                    case proveFormulaAuto depth ctx p b0 of
                        Ok ( pIdx, b1 ) ->
                            emitChecked (NOrLeft q pIdx) b1

                        Err _ ->
                            proveFormulaAuto depth ctx q b0
                                |> Result.andThen (\( qIdx, b1 ) -> emitChecked (NOrRight p qIdx) b1)

                FFalse ->
                    emitContradiction ctx FFalse b0

                FReach _ _ ->
                    Err (Failure "Raw reduction is internal")

                FEval a b ->
                    emitEvalChain 300 a b b0

                FEq _ _ ->
                    trySequence
                        [ \() -> emitContradiction ctx goal b0
                        , \() -> proveByCompute 400 ctx goal b0
                        , \() -> emitOmega ctx goal b0
                        , \() -> proveByHypRewriteAndCompute 6 ctx goal b0
                        , \() ->
                            if depth > 0 then
                                proveByCaseSplitAuto (depth - 1) ctx goal b0

                            else
                                Err (Failure ("Could not prove: " ++ Spec.formulaToString goal))
                        ]


{-| Search for a finite common reduct without assuming termination of
either term. Every transition, including steps before a symbolic block,
must be replayed by the kernel. The search budget is local to refl and
never supplements an explicit compute command.
-}
convert : Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
convert left right b =
    let
        path target current rev remaining =
            if remaining == 0 || current == target then
                ( current, rev )

            else
                case Check.boundedStep Elm.stepRaw b.prog current of
                    Nothing ->
                        ( current, rev )

                    Just next ->
                        if next == current then
                            ( current, rev )

                        else
                            path target next (current :: rev) (remaining - 1)

        chain start steps builder =
            let
                follow term res =
                    res
                        |> Result.andThen
                            (\( i, acc ) ->
                                emitChecked (NDelta term) acc
                                    |> Result.andThen (\( j, out ) -> emitChecked (NTrans i j) out)
                            )
            in
            List.foldr follow (emitChecked (NRefl start) builder) steps

        combine ls rs =
            chain left ls b
                |> Result.andThen
                    (\( i, next ) ->
                        chain right rs next
                            |> Result.andThen (\( j, out ) -> emitChecked (NSym j) out)
                            |> Result.andThen (\( j, out ) -> emitChecked (NTrans i j) out)
                    )

        ( l, lsRev ) =
            path right left [] 96
    in
    if Elm.equivalent l right then
        combine lsRev []

    else
        let
            ( r, rsRev ) =
                path left right [] 96
        in
        if Elm.equivalent r left then
            combine [] rsRev

        else if Elm.equivalent l r then
            combine lsRev rsRev

        else
            Err (Failure "No common call-by-value reduct")


proveByCompute : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByCompute fuel ctx goal b0 =
    case goal of
        FForAll x body ->
            proveByCompute fuel ctx body b0
                |> Result.andThen (\( bIdx, b1 ) -> emitChecked (NForAllIntro x bIdx) b1)

        FEq a b ->
            case emitComputeEq fuel a b b0 of
                Ok res ->
                    Ok res

                Err _ ->
                    convert a b b0
                        |> resultOrElse (\() -> proveByHypRewriteAndCompute 4 ctx goal b0)

        FEval a b ->
            emitEvalChain fuel a b b0

        FTrue ->
            emitChecked NTrueIntro b0

        _ ->
            Err (Failure ("Cannot discharge non-equality goal by computation: " ++ Spec.formulaToString goal))


proveByHypRewriteAndCompute : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByHypRewriteAndCompute rounds ctx goal b0 =
    let
        finish changed current b =
            case current of
                FEq a z ->
                    trySequence
                        [ \() -> emitComputeEq 600 a z b
                        , \() ->
                            if changed && rounds > 1 then
                                proveByHypRewriteAndCompute (rounds - 1) ctx current b

                            else
                                Err (Failure "No more rewrite rounds")
                        , \() -> emitOmega ctx current b
                        ]

                _ ->
                    Err (Failure ("Could not prove after rewriting hypotheses: " ++ Spec.formulaToString current))
    in
    extractEqualityHyps ctx.hyps b0
        |> Result.andThen (\( equalities, b ) -> rewriteAll Hypotheses equalities finish goal b)


{-| Extract direct equalities plus implied equalities from:

1.  `FEq (EPrim PEq [a, b]) (EBool True)` -> `FEq a b` (via `AxEqBoolTrue`)
2.  `FEq expr (EBool True)` that reduces via `NCompute` + `AxEqBoolRefl` to `FEq (EPrim PEq [a, b]) (EBool True)` -> `FEq a b`
3.  `FEq a b` where `a` and `b` reduce (optionally after rewriting with other hyps) to matching `ECtor c args1 == ECtor c args2` -> field equalities via `NCtorInj`!

-}
extractEqualityHyps : List ( Formula, Int ) -> Builder -> Result ProofError ( List ( Int, Expr, Expr ), Builder )
extractEqualityHyps hyps b0 =
    let
        rawEqs =
            List.filterMap
                (\( f, idx ) ->
                    case f of
                        FEq a b ->
                            Just ( idx, a, b )

                        _ ->
                            Nothing
                )
                hyps

        extractInjections eqIdx a b acc bAcc =
            case ( a, b ) of
                ( ECtor c1 xs, ECtor c2 ys ) ->
                    if c1 == c2 && List.length xs == List.length ys then
                        List.indexedMap (\i ( x, y ) -> ( i, x, y )) (List.map2 Tuple.pair xs ys)
                            |> List.foldl
                                (\( fi, x, y ) ( a2, b2 ) ->
                                    case emitChecked (NCtorInj fi eqIdx) b2 of
                                        Ok ( injIdx, b3 ) ->
                                            let
                                                a3 =
                                                    ( injIdx, x, y ) :: a2
                                            in
                                            extractInjections injIdx x y a3 b3

                                        Err _ ->
                                            ( a2, b2 )
                                )
                                ( acc, bAcc )

                    else
                        ( acc, bAcc )

                _ ->
                    ( acc, bAcc )

        rewriteAndReduceHyp eqIdx a b bAcc =
            let
                applyOther ( oIdx, u, v ) st =
                    if oIdx /= st.idx && containsExpr u st.lhs then
                        let
                            nextA =
                                replaceExprInExpr u v st.lhs

                            tmpl =
                                FEq (replaceExprInExpr u (EVar "$hrw") st.lhs) st.rhs
                        in
                        case emitChecked (NSubst "$hrw" tmpl oIdx st.idx) st.builder of
                            Ok ( newIdx, ba2 ) ->
                                { idx = newIdx, lhs = nextA, rhs = st.rhs, builder = ba2 }

                            Err _ ->
                                st

                    else
                        st

                rw1 =
                    List.foldl applyOther { idx = eqIdx, lhs = a, rhs = b, builder = bAcc } rawEqs

                rw =
                    List.foldl applyOther rw1 rawEqs

                ( fa, aRed ) =
                    reduceToNormal rw.builder.prog 200 rw.lhs

                ( fb, bRed ) =
                    reduceToNormal rw.builder.prog 200 rw.rhs
            in
            if aRed == rw.lhs && bRed == rw.rhs then
                rw

            else
                case
                    emitChecked (NCompute 0 fa aRed rw.lhs) rw.builder
                        |> Result.andThen (\( e1, b2 ) -> emitChecked (NTrans e1 rw.idx) b2)
                        |> Result.andThen
                            (\( t1, b3 ) ->
                                emitChecked (NCompute fb 0 rw.rhs bRed) b3
                                    |> Result.andThen (\( e2, b4 ) -> emitChecked (NTrans t1 e2) b4)
                            )
                of
                    Ok ( finIdx, b5 ) ->
                        { idx = finIdx, lhs = aRed, rhs = bRed, builder = b5 }

                    Err _ ->
                        rw

        expandOne ( f, idx ) ( acc, bAcc ) =
            case f of
                FEq a b ->
                    let
                        base =
                            ( idx, a, b ) :: acc
                    in
                    case ( a, b ) of
                        ( EPrim PEq [ x, y ], EBool True ) ->
                            case emitChecked (NIntAxiom (AxEqBoolTrue x y)) bAcc |> Result.andThen (\( ax, b1 ) -> emitChecked (NModusPonens ax idx) b1) of
                                Ok ( eqIdx, b2 ) ->
                                    ( ( eqIdx, x, y ) :: base, b2 )

                                Err _ ->
                                    ( base, bAcc )

                        ( _, EBool True ) ->
                            case emitSimplifySelfEqs 200 a bAcc of
                                Ok ( eqA, EPrim PEq [ x, y ], b1 ) ->
                                    case
                                        emitChecked (NSym eqA) b1
                                            |> Result.andThen (\( symA, b2 ) -> emitChecked (NTrans symA idx) b2)
                                            |> Result.andThen (\( peqIdx, b3 ) -> emitChecked (NIntAxiom (AxEqBoolTrue x y)) b3 |> Result.andThen (\( ax, b4 ) -> emitChecked (NModusPonens ax peqIdx) b4))
                                    of
                                        Ok ( eqXY, b5 ) ->
                                            case y of
                                                EVar _ ->
                                                    case emitChecked (NSym eqXY) b5 of
                                                        Ok ( symXY, b6 ) ->
                                                            ( ( symXY, y, x ) :: ( eqXY, x, y ) :: base, b6 )

                                                        Err _ ->
                                                            ( ( eqXY, x, y ) :: base, b5 )

                                                _ ->
                                                    ( ( eqXY, x, y ) :: base, b5 )

                                        Err _ ->
                                            ( base, bAcc )

                                _ ->
                                    let
                                        red =
                                            rewriteAndReduceHyp idx a b bAcc
                                    in
                                    if red.lhs /= a || red.rhs /= b then
                                        ( ( red.idx, red.lhs, red.rhs ) :: base, red.builder )

                                    else
                                        ( base, bAcc )

                        _ ->
                            let
                                red =
                                    rewriteAndReduceHyp idx a b bAcc

                                withRed =
                                    if red.lhs /= a || red.rhs /= b then
                                        ( red.idx, red.lhs, red.rhs ) :: base

                                    else
                                        base
                            in
                            extractInjections red.idx red.lhs red.rhs withRed red.builder

                _ ->
                    ( acc, bAcc )

        ( collected, bFinal ) =
            List.foldl expandOne ( [], b0 ) hyps
    in
    Ok ( List.reverse collected, bFinal )


proveByCaseSplitAuto : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByCaseSplitAuto depth ctx goal b0 =
    -- First rewrite any known equalities & simplify `(x + 1) - 1` / `x == x` so we see the true blocking expression!
    let
        ( simplifiedGoal, reducedHyps, bPre ) =
            prepareGoalForSplit ctx goal b0

        ctxPre =
            { ctx | hyps = reducedHyps }
    in
    -- 0. Try instantiating any `FForAll` induction hypotheses with case variables that actually appear in `simplifiedGoal`!
    case instantiateForAllHyps simplifiedGoal ctxPre bPre of
        ( extraHyps, bInst ) ->
            let
                ctxInst =
                    { ctxPre | hyps = extraHyps ++ ctxPre.hyps }
            in
            if not (List.isEmpty extraHyps) then
                case proveFormulaAuto depth ctxInst goal bInst of
                    Ok res ->
                        Ok res

                    Err _ ->
                        splitOnBlockingExpr depth ctxInst simplifiedGoal goal bInst

            else
                splitOnBlockingExpr depth ctxInst simplifiedGoal goal bInst


splitOnBlockingExpr : Int -> ProofCtx -> Formula -> Formula -> Builder -> Result ProofError ( Int, Builder )
splitOnBlockingExpr depth ctx simplifiedGoal origGoal b0 =
    let
        decided expr =
            Set.member (Elm.structuralKey expr) ctx.decided
                || List.any
                    (\( f, _ ) ->
                        case f of
                            FEq a (EBool _) ->
                                a == expr

                            FEq a (ECtor _ _) ->
                                a == expr

                            _ ->
                                False
                    )
                    ctx.hyps

        choose expr proof =
            if decided expr then
                Err (Failure "Case already decided")

            else
                proof { ctx | decided = Set.insert (Elm.structuralKey expr) ctx.decided }

        split expr typeName =
            choose expr
                (\local ->
                    case expr of
                        EVar v ->
                            proveByStructuralInduct depth local v origGoal b0
                                |> resultOrElse (\() -> splitOnTotalExpr depth local typeName expr origGoal b0)

                        _ ->
                            splitOnTotalExpr depth local typeName expr origGoal b0
                )

        boolean test =
            choose test
                (\local ->
                    let
                        branch val b =
                            let
                                h =
                                    FEq test (EBool val)
                            in
                            emitChecked (NAssume h) b
                                |> Result.andThen (\( i, next ) -> proveFormulaAuto depth { local | hyps = ( h, i ) :: local.hyps } origGoal next)
                    in
                    branch True b0
                        |> Result.andThen
                            (\( i, next ) ->
                                branch False next |> Result.andThen (\( j, out ) -> emitChecked (NBoolCases test i j) out)
                            )
                )

        fallback () =
            let
                relevant =
                    Spec.formulaFreeVars simplifiedGoal

                available x =
                    Set.member x relevant && not (decided (EVar x))

                candidates =
                    findBlockingCaseVars ctx.prog simplifiedGoal ++ Dict.keys ctx.paramTypes
            in
            tryFirstCandidate
                (\x -> choose (EVar x) (\local -> proveByStructuralInduct depth local x origGoal b0))
                (List.filter available (dedupStrings candidates))
                (Failure ("Auto could not prove: " ++ Spec.formulaToString origGoal))
    in
    case findUnsplitMaybeMapHyp simplifiedGoal ctx of
        Just expr ->
            split expr "Maybe"

        Nothing ->
            case findBlockingCondition ctx.prog simplifiedGoal of
                Just test ->
                    case findBlockingCaseInExpr (Spec.program ctx.prog) test of
                        Just ( expr, typeName ) ->
                            split expr typeName

                        Nothing ->
                            if decided test then
                                fallback ()

                            else
                                boolean test

                Nothing ->
                    case findBlockingCaseScrut (Spec.program ctx.prog) simplifiedGoal of
                        Just ( expr, typeName ) ->
                            if decided expr then
                                fallback ()

                            else
                                split expr typeName

                        Nothing ->
                            fallback ()


findUnsplitMaybeMapHyp : Formula -> ProofCtx -> Maybe Expr
findUnsplitMaybeMapHyp simplifiedGoal ctx =
    let
        goalVars =
            Spec.formulaFreeVars simplifiedGoal

        alreadySplit e =
            List.any
                (\( f, _ ) ->
                    case f of
                        FEq lhs (ECtor "Just" _) ->
                            lhs == e

                        FEq lhs (ECtor "Nothing" []) ->
                            lhs == e

                        _ ->
                            False
                )
                ctx.hyps
    in
    firstJust
        (\( f, _ ) ->
            case f of
                FEq (EApp (EApp (EGlobal "Maybe.map") _) scrut) (ECtor "Just" _) ->
                    case scrut of
                        ECtor "Just" _ ->
                            Nothing

                        ECtor "Nothing" [] ->
                            Nothing

                        _ ->
                            if
                                Elm.isTotalExpr (Spec.program ctx.prog) scrut
                                    && not (alreadySplit scrut)
                                    && Set.isEmpty (Set.diff (Elm.freeVars scrut) goalVars)
                            then
                                Just scrut

                            else
                                Nothing

                _ ->
                    Nothing
        )
        ctx.hyps


freshFields : String -> Set.Set String -> Int -> List String
freshFields prefix avoid arity =
    let
        add i ( names, used ) =
            let
                name =
                    freshIdent used (prefix ++ String.fromInt i)
            in
            ( name :: names, Set.insert name used )
    in
    List.range 0 (arity - 1) |> List.foldl add ( [], avoid ) |> Tuple.first |> List.reverse


{-| Structural induction and splitting use the same constructor order,
fresh fields, and index table. A failed branch never enters the table.
-}
deriveCases :
    List Elm.CtorDecl
    -> Set.Set String
    -> Binder
    -> Formula
    -> (String -> List String -> Expr -> Builder -> Result ProofError ( Int, Builder ))
    -> Builder
    -> Result ProofError ( Int, Builder )
deriveCases constructors avoid binder body prove builder =
    let
        branch ctor ( vars, indices, b ) =
            let
                names =
                    freshFields "$field_" avoid ctor.arity
            in
            prove ctor.name names (ECtor ctor.name (List.map EVar names)) b
                |> Result.map (\( i, next ) -> ( ( ctor.name, names ) :: vars, i :: indices, next ))

        complete ( vars, indices, b ) =
            emitChecked (NInduct (Typing.typeName binder.sort) binder body (List.reverse vars) (List.reverse indices)) b
    in
    foldResult branch ( [], [], builder ) constructors |> Result.andThen complete


splitOnTotalExpr : Int -> ProofCtx -> String -> Expr -> Formula -> Builder -> Result ProofError ( Int, Builder )
splitOnTotalExpr depth ctx typeName scrutExpr goal b0 =
    if not (Elm.isTotalExpr (Spec.program ctx.prog) scrutExpr) then
        Err (Failure ("Cannot case-split non-total expression: " ++ Elm.exprToString scrutExpr))

    else
        case Dict.get typeName (Spec.program ctx.prog).types of
            Nothing ->
                Err (Failure ("Unknown ADT type for split: " ++ typeName))

            Just typeDecl ->
                let
                    hypsFree =
                        List.foldl (\( h, _ ) acc -> Set.union (Spec.formulaFreeVars h) acc) Set.empty ctx.hyps

                    baseAvoid =
                        Set.union hypsFree (Set.union (Elm.freeVars scrutExpr) (Spec.formulaFreeVars goal))

                    scVar =
                        freshIdent baseAvoid "$sc"

                    inductBody =
                        FImplies (FEq scrutExpr (EVar scVar)) goal

                    binder =
                        inductionBinder ctx typeName scVar inductBody

                    prove _ _ value b =
                        let
                            hypothesis =
                                FEq scrutExpr value
                        in
                        emitChecked (NAssume hypothesis) b
                            |> Result.andThen
                                (\( h, next ) ->
                                    proveFormulaAuto depth { ctx | hyps = ( hypothesis, h ) :: ctx.hyps } goal next
                                )
                            |> Result.andThen (\( i, next ) -> emitChecked (NDischarge hypothesis i) next)
                in
                deriveCases typeDecl.ctors (Set.insert scVar baseAvoid) binder inductBody prove b0
                    |> Result.andThen (\( i, b1 ) -> emitChecked (NForAllElim scrutExpr i) b1)
                    |> Result.andThen
                        (\( imp, b2 ) ->
                            emitChecked (NRefl scrutExpr) b2
                                |> Result.andThen (\( i, b3 ) -> emitChecked (NModusPonens imp i) b3)
                        )


prepareGoalForSplit : ProofCtx -> Formula -> Builder -> ( Formula, List ( Formula, Int ), Builder )
prepareGoalForSplit ctx goal b0 =
    let
        eqRewrites =
            List.concatMap
                (\( f, _ ) ->
                    case f of
                        FEq a b ->
                            let
                                ( _, aRed ) =
                                    reduceToNormal ctx.prog 50 a
                            in
                            if aRed /= a then
                                [ ( a, b ), ( aRed, b ) ]

                            else
                                [ ( a, b ) ]

                        _ ->
                            []
                )
                ctx.hyps

        simpExprOne e =
            let
                e1 =
                    List.foldl (\( a, b ) acc -> replaceExprInExpr a b acc) e eqRewrites

                e2 =
                    Check.reduce 200 ctx.prog e1

                e3 =
                    case findSelfEqSubterm e2 of
                        Just x ->
                            replaceExprInExpr (EPrim PEq [ x, x ]) (EBool True) e2

                        Nothing ->
                            e2

                e4 =
                    case findAddSubSubterm e3 of
                        Just ( x, k ) ->
                            replaceExprInExpr (EPrim PSub [ EPrim PAdd [ x, k ], k ]) x e3

                        Nothing ->
                            e3
            in
            Check.reduce 200 ctx.prog e4

        applySimp e =
            e |> simpExprOne |> simpExprOne |> simpExprOne

        simpGoal =
            case goal of
                FEq l r ->
                    FEq (applySimp l) (applySimp r)

                _ ->
                    goal
    in
    ( simpGoal, ctx.hyps, b0 )


instantiateForAllHyps : Formula -> ProofCtx -> Builder -> ( List ( Formula, Int ), Builder )
instantiateForAllHyps simplifiedGoal ctx b0 =
    let
        goalVars =
            Spec.formulaFreeVars simplifiedGoal

        forAllHyps =
            List.filterMap
                (\( f, idx ) ->
                    case f of
                        FForAll x body ->
                            Just ( x, body, idx )

                        _ ->
                            Nothing
                )
                ctx.hyps

        candidateVars =
            List.concatMap
                (\( f, _ ) ->
                    case f of
                        FEq _ (ECtor _ args) ->
                            List.filterMap
                                (\a ->
                                    case a of
                                        EVar v ->
                                            if Set.member v goalVars then
                                                Just (EVar v)

                                            else
                                                Nothing

                                        _ ->
                                            Nothing
                                )
                                args

                        _ ->
                            []
                )
                ctx.hyps

        go pairs acc bAcc =
            case pairs of
                [] ->
                    ( acc, bAcc )

                ( ( x, body, idx ), witness ) :: rest ->
                    let
                        instF =
                            Spec.substFormula x.name witness body
                    in
                    if findHyp instF ctx.hyps /= Nothing || findHyp instF acc /= Nothing then
                        go rest acc bAcc

                    else
                        case emitChecked (NForAllElim witness idx) bAcc of
                            Ok ( instIdx, b1 ) ->
                                go rest (( instF, instIdx ) :: acc) b1

                            Err _ ->
                                go rest acc bAcc

        allPairs =
            List.concatMap (\fa -> List.map (\w -> ( fa, w )) candidateVars) forAllHyps
    in
    go allPairs [] b0


findBlockingCaseScrut : Program -> Formula -> Maybe ( Expr, String )
findBlockingCaseScrut prog goal =
    case goal of
        FEq a b ->
            findBlockingCaseInExpr prog a |> maybeOrElse (\() -> findBlockingCaseInExpr prog b)

        _ ->
            Nothing


findBlockingCaseInExpr : Program -> Expr -> Maybe ( Expr, String )
findBlockingCaseInExpr prog e =
    case e of
        ECase scrut arms ->
            findBlockingCaseInExpr prog scrut
                |> maybeOrElse
                    (\() ->
                        inferTypeFromLoweredArms prog arms
                            |> Maybe.map (\t -> ( scrut, t ))
                    )

        EApp f a ->
            findBlockingCaseInExpr prog f |> maybeOrElse (\() -> findBlockingCaseInExpr prog a)

        ECtor _ args ->
            firstJust (findBlockingCaseInExpr prog) args

        ERecord fs ->
            firstJust (\( _, v ) -> findBlockingCaseInExpr prog v) fs

        EAccess r _ ->
            findBlockingCaseInExpr prog r

        EPrim _ args ->
            firstJust (findBlockingCaseInExpr prog) args

        EIf c t f ->
            findBlockingCaseInExpr prog c
                |> maybeOrElse (\() -> findBlockingCaseInExpr prog t)
                |> maybeOrElse (\() -> findBlockingCaseInExpr prog f)

        _ ->
            Nothing


proveByStructuralInduct : Int -> ProofCtx -> String -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByStructuralInduct depth ctx varName goal b0 =
    let
        maybeType =
            Dict.get varName ctx.paramTypes
                |> Maybe.map Typing.typeName
                |> Maybe.andThen
                    (\t ->
                        if Dict.member t (Spec.program ctx.prog).types then
                            Just t

                        else
                            Nothing
                    )
                |> (\m ->
                        case m of
                            Just t ->
                                Just t

                            Nothing ->
                                inferVarTypeFromBlockingCase ctx.prog varName goal
                   )
    in
    case maybeType of
        Nothing ->
            Err (Failure ("Cannot determine ADT type of `" ++ varName ++ "` for structural induction"))

        Just "Bool" ->
            let
                hTFormula =
                    FEq (EVar varName) (EBool True)

                hFFormula =
                    FEq (EVar varName) (EBool False)
            in
            emitChecked (NAssume hTFormula) b0
                |> Result.andThen
                    (\( hT, b1 ) ->
                        proveFormulaAuto depth { ctx | hyps = ( hTFormula, hT ) :: ctx.hyps } goal b1
                            |> Result.andThen
                                (\( tIdx, b2 ) ->
                                    emitChecked (NAssume hFFormula) b2
                                        |> Result.andThen
                                            (\( hF, b3 ) ->
                                                proveFormulaAuto depth { ctx | hyps = ( hFFormula, hF ) :: ctx.hyps } goal b3
                                                    |> Result.andThen (\( fIdx, b4 ) -> emitChecked (NBoolCases (EVar varName) tIdx fIdx) b4)
                                            )
                                )
                    )

        Just typeName ->
            case Dict.get typeName (Spec.program ctx.prog).types of
                Nothing ->
                    Err (Failure ("Unknown ADT type `" ++ typeName ++ "`"))

                Just typeDecl ->
                    -- Discharge any hypotheses mentioning `varName` before NInduct, then re-apply after!
                    let
                        ( dependentHyps, independentHyps ) =
                            List.partition (\( f, _ ) -> Set.member varName (Spec.formulaFreeVars f)) ctx.hyps

                        inductBody =
                            List.foldr (\( f, _ ) acc -> FImplies f acc) goal dependentHyps

                        binder =
                            inductionBinder ctx typeName varName inductBody

                        hypsFree =
                            List.foldl (\( h, _ ) acc -> Set.union (Spec.formulaFreeVars h) acc) Set.empty independentHyps

                        avoid =
                            Set.insert varName (Set.union hypsFree (Spec.formulaFreeVars inductBody))

                        assume ( _, hyp ) ( facts, b ) =
                            emitChecked (NAssume hyp) b
                                |> Result.map (\( i, next ) -> ( ( hyp, i ) :: facts, next ))

                        prove ctor vars value b =
                            let
                                hypotheses =
                                    Spec.inductionHypotheses (Spec.program ctx.prog) binder inductBody ctor vars

                                target =
                                    Spec.substFormula varName value inductBody
                            in
                            foldResult assume ( independentHyps, b ) hypotheses
                                |> Result.andThen (\( facts, next ) -> proveFormulaAuto depth { ctx | hyps = facts } target next)

                        reapply ( _, hyp ) ( i, next ) =
                            emitChecked (NModusPonens i hyp) next
                    in
                    deriveCases typeDecl.ctors avoid binder inductBody prove b0
                        |> Result.andThen (\( i, next ) -> emitChecked (NForAllElim (EVar varName) i) next)
                        |> Result.andThen (\result -> foldResult reapply result dependentHyps)


findBlockingCondition : Spec.Environment -> Formula -> Maybe Expr
findBlockingCondition prog goal =
    case goal of
        FEq a b ->
            let
                ( _, aRed ) =
                    reduceToNormal prog 150 a

                ( _, bRed ) =
                    reduceToNormal prog 150 b
            in
            firstIfCond aRed |> maybeOrElse (\() -> firstIfCond bRed)

        _ ->
            Nothing


firstIfCond : Expr -> Maybe Expr
firstIfCond expr =
    case expr of
        EIf c _ _ ->
            case c of
                EBool _ ->
                    Nothing

                _ ->
                    Just c

        EPrim PAnd [ a, _ ] ->
            case a of
                EBool _ ->
                    Nothing

                _ ->
                    firstIfCond a |> maybeOrElse (\() -> Just a)

        EPrim POr [ a, _ ] ->
            case a of
                EBool _ ->
                    Nothing

                _ ->
                    firstIfCond a |> maybeOrElse (\() -> Just a)

        EPrim _ args ->
            firstJust firstIfCond args

        ECtor _ args ->
            firstJust firstIfCond args

        EApp f a ->
            firstIfCond f |> maybeOrElse (\() -> firstIfCond a)

        ECase s _ ->
            firstIfCond s

        EAccess r _ ->
            firstIfCond r

        _ ->
            Nothing


findBlockingCaseVars : Spec.Environment -> Formula -> List String
findBlockingCaseVars prog goal =
    case goal of
        FEq a b ->
            collectCaseVars (Check.reduce 100 prog a) ++ collectCaseVars (Check.reduce 100 prog b)

        _ ->
            []


collectCaseVars : Expr -> List String
collectCaseVars expr =
    case expr of
        ECase (EVar v) _ ->
            [ v ]

        ECase s arms ->
            collectCaseVars s ++ List.concatMap (\( _, body ) -> collectCaseVars body) arms

        EApp f a ->
            collectCaseVars f ++ collectCaseVars a

        ECtor _ args ->
            List.concatMap collectCaseVars args

        EPrim _ args ->
            List.concatMap collectCaseVars args

        EIf c t f ->
            collectCaseVars c ++ collectCaseVars t ++ collectCaseVars f

        EAccess r _ ->
            collectCaseVars r

        _ ->
            []


inferVarTypeFromBlockingCase : Spec.Environment -> String -> Formula -> Maybe String
inferVarTypeFromBlockingCase prog varName goal =
    let
        findInExpr e =
            case e of
                ECase (EVar v) arms ->
                    if v == varName then
                        inferTypeFromLoweredArms (Spec.program prog) arms

                    else
                        Nothing

                ECase s arms ->
                    findInExpr s |> maybeOrElse (\() -> firstJust (\( _, b ) -> findInExpr b) arms)

                EApp f a ->
                    findInExpr f |> maybeOrElse (\() -> findInExpr a)

                ECtor _ args ->
                    firstJust findInExpr args

                EPrim _ args ->
                    firstJust findInExpr args

                EIf c t f ->
                    findInExpr c |> maybeOrElse (\() -> findInExpr t) |> maybeOrElse (\() -> findInExpr f)

                _ ->
                    Nothing
    in
    case goal of
        FEq a b ->
            findInExpr (Check.reduce 100 prog a) |> maybeOrElse (\() -> findInExpr (Check.reduce 100 prog b))

        _ ->
            Nothing


inferTypeFromLoweredArms : Program -> List ( Pattern, Expr ) -> Maybe String
inferTypeFromLoweredArms prog arms =
    let
        ctorNames =
            List.filterMap
                (\( pat, _ ) ->
                    case pat of
                        PCtor c _ ->
                            Just c

                        _ ->
                            Nothing
                )
                arms
    in
    Dict.toList prog.types
        |> List.filterMap
            (\( tName, tDecl ) ->
                let
                    names =
                        Set.fromList (List.map .name tDecl.ctors)
                in
                if not (List.isEmpty ctorNames) && List.all (\c -> Set.member c names) ctorNames then
                    Just tName

                else
                    Nothing
            )
        |> List.head


emitContradiction : ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
emitContradiction ctx goal b0 =
    let
        findAfterRewrite hyps =
            let
                eqHyps =
                    List.filterMap
                        (\( f, idx ) ->
                            case f of
                                FEq a b ->
                                    Just ( idx, a, b )

                                _ ->
                                    Nothing
                        )
                        hyps

                tryPair ( i1, a, b ) ( i2, u, v ) =
                    if i1 /= i2 && containsExpr u a then
                        let
                            nextA =
                                replaceExprInExpr u v a

                            ( fa, aRed ) =
                                reduceToNormal b0.prog 200 nextA

                            ( fb, bRed ) =
                                reduceToNormal b0.prog 200 b
                        in
                        if Elm.headsDistinct aRed bRed then
                            let
                                tmpl =
                                    FEq (replaceExprInExpr u (EVar "$crw") a) b
                            in
                            emitChecked (NSubst "$crw" tmpl i2 i1) b0
                                |> Result.andThen
                                    (\( rwIdx, b1 ) ->
                                        emitChecked (NCompute 0 fa aRed nextA) b1
                                            |> Result.andThen (\( e1, b2 ) -> emitChecked (NTrans e1 rwIdx) b2)
                                            |> Result.andThen
                                                (\( t1, b3 ) ->
                                                    emitChecked (NCompute fb 0 b bRed) b3
                                                        |> Result.andThen (\( e2, b4 ) -> emitChecked (NTrans t1 e2) b4)
                                                        |> Result.andThen (\( fin, b5 ) -> emitChecked (NCtorDisj fin) b5)
                                                        |> Result.andThen (\( fIdx, b6 ) -> emitChecked (NExFalso goal fIdx) b6)
                                                )
                                    )

                        else
                            Err (Failure "No rewrite contradiction")

                    else
                        Err (Failure "No rewrite match")

                pairs =
                    List.concatMap (\p1 -> List.map (\p2 -> ( p1, p2 )) eqHyps) eqHyps
            in
            tryFirstCandidate (\( p1, p2 ) -> tryPair p1 p2) pairs (Failure "No contradiction found in local hypotheses")

        findDirect hyps =
            case hyps of
                [] ->
                    findAfterRewrite ctx.hyps

                ( FFalse, idx ) :: _ ->
                    emitChecked (NExFalso goal idx) b0

                ( FEq a b, idx ) :: rest ->
                    let
                        ( fa, aRed ) =
                            reduceToNormal b0.prog 200 a

                        ( fb, bRed ) =
                            reduceToNormal b0.prog 200 b
                    in
                    if Elm.headsDistinct aRed bRed then
                        emitChecked (NCompute 0 fa aRed a) b0
                            |> Result.andThen
                                (\( eq1, b1 ) ->
                                    emitChecked (NCompute fb 0 b bRed) b1
                                        |> Result.andThen
                                            (\( eq2, b2 ) ->
                                                emitChecked (NTrans eq1 idx) b2
                                                    |> Result.andThen (\( eq12, b3 ) -> emitChecked (NTrans eq12 eq2) b3)
                                                    |> Result.andThen (\( eqFin, b4 ) -> emitChecked (NCtorDisj eqFin) b4)
                                                    |> Result.andThen (\( fIdx, b5 ) -> emitChecked (NExFalso goal fIdx) b5)
                                            )
                                )

                    else
                        -- Check for complementary equality hypothesis: `a == True` vs `a == False`
                        case findConflictingEq aRed bRed rest b0 of
                            Just hit ->
                                -- aRed == bRed and hit.aRed == hit.bRed where aRed == hit.aRed and headsDistinct bRed hit.bRed
                                emitChecked (NCompute 0 fa aRed a) hit.builder
                                    |> Result.andThen
                                        (\( e1, b2 ) ->
                                            emitChecked (NCompute fb 0 b bRed) b2
                                                |> Result.andThen (\( e2, b3 ) -> emitChecked (NTrans e1 idx) b3 |> Result.andThen (\( t1, b4 ) -> emitChecked (NTrans t1 e2) b4))
                                                |> Result.andThen
                                                    (\( arBr, b5 ) ->
                                                        emitChecked (NCompute 0 hit.fa hit.aRed (fstEq hit.otherIdx b5)) b5
                                                            |> Result.andThen
                                                                (\( o1, b6 ) ->
                                                                    emitChecked (NCompute hit.fb 0 (sndEq hit.otherIdx b6) hit.bRed) b6
                                                                        |> Result.andThen (\( o2, b7 ) -> emitChecked (NTrans o1 hit.otherIdx) b7 |> Result.andThen (\( t2, b8 ) -> emitChecked (NTrans t2 o2) b8))
                                                                        |> Result.andThen
                                                                            (\( arBr2, b9 ) ->
                                                                                emitChecked (NSym arBr) b9
                                                                                    |> Result.andThen (\( sym1, b10 ) -> emitChecked (NTrans sym1 arBr2) b10)
                                                                                    |> Result.andThen (\( conflict, b11 ) -> emitChecked (NCtorDisj conflict) b11)
                                                                                    |> Result.andThen (\( fIdx, b12 ) -> emitChecked (NExFalso goal fIdx) b12)
                                                                            )
                                                                )
                                                    )
                                        )

                            Nothing ->
                                findDirect rest

                ( FNot p, nIdx ) :: rest ->
                    case findHyp p ctx.hyps of
                        Just pIdx ->
                            emitChecked (NNotElim nIdx pIdx) b0
                                |> Result.andThen (\( fIdx, b1 ) -> emitChecked (NExFalso goal fIdx) b1)

                        Nothing ->
                            findDirect rest

                _ :: rest ->
                    findDirect rest
    in
    findDirect ctx.hyps


fstEq : Int -> Builder -> Expr
fstEq idx b =
    case Array.get idx b.facts |> Maybe.map Spec.conclusionOf of
        Just (FEq a _) ->
            a

        _ ->
            EUnit


sndEq : Int -> Builder -> Expr
sndEq idx b =
    case Array.get idx b.facts |> Maybe.map Spec.conclusionOf of
        Just (FEq _ y) ->
            y

        _ ->
            EUnit


type alias ConflictHit =
    { otherIdx : Int
    , builder : Builder
    , fa : Int
    , aRed : Expr
    , fb : Int
    , bRed : Expr
    }


findConflictingEq : Expr -> Expr -> List ( Formula, Int ) -> Builder -> Maybe ConflictHit
findConflictingEq targetL targetR hyps b =
    case hyps of
        [] ->
            Nothing

        ( FEq a b2, idx ) :: rest ->
            let
                ( fa, aRed ) =
                    reduceToNormal b.prog 150 a

                ( fb, bRed ) =
                    reduceToNormal b.prog 150 b2
            in
            if aRed == targetL && Elm.headsDistinct targetR bRed then
                Just
                    { otherIdx = idx
                    , builder = b
                    , fa = fa
                    , aRed = aRed
                    , fb = fb
                    , bRed = bRed
                    }

            else
                findConflictingEq targetL targetR rest b

        _ :: rest ->
            findConflictingEq targetL targetR rest b
