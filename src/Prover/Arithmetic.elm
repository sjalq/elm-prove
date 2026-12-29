module Prover.Arithmetic exposing (emitOmega)

{-| Derive integer inequalities by producing explicit kernel steps.
-}

import Array
import Dict
import Prover.Build exposing (Builder, ProofCtx, emitChecked, emptyCtx, extend, findHyp, foldResult, freshIdent, reduceToNormal, reduceToValue, resultOrElse, trySequence)
import Prover.Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Binder, Expr(..), PrimOp(..), Sort(..))
import Prover.Rewrite exposing (containsExpr, emitComputeEq, replaceExprInExpr)
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..))
import Prover.Verification exposing (ProofError(..))
import Set


emitOmega : ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
emitOmega ctx goal b0 =
    case goal of
        FAnd p q ->
            emitOmega ctx p b0
                |> Result.andThen
                    (\( pIdx, b1 ) ->
                        emitOmega ctx q b1
                            |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NAndIntro pIdx qIdx) b2)
                    )

        FImplies p q ->
            emitChecked (NAssume p) b0
                |> Result.andThen
                    (\( hIdx, b1 ) ->
                        extend ctx p hIdx b1
                            |> Result.andThen (\( local, out ) -> emitOmega local q out)
                            |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                    )

        FEq (EPrim PGt [ a, b ]) (EBool True) ->
            -- Rewrite `a > b` to `b < a` via AxGtToLt
            emitChecked (NIntAxiom (AxGtToLt a b)) b0
                |> Result.andThen
                    (\( axIdx, b1 ) ->
                        emitOmega ctx (FEq (EPrim PLt [ b, a ]) (EBool True)) b1
                            |> Result.andThen (\( ltIdx, b2 ) -> emitChecked (NTrans axIdx ltIdx) b2)
                    )

        FEq (EPrim PGe [ a, b ]) (EBool True) ->
            -- Rewrite `a >= b` to `b <= a` via AxGeToLe
            emitChecked (NIntAxiom (AxGeToLe a b)) b0
                |> Result.andThen
                    (\( axIdx, b1 ) ->
                        emitOmega ctx (FEq (EPrim PLe [ b, a ]) (EBool True)) b1
                            |> Result.andThen (\( leIdx, b2 ) -> emitChecked (NTrans axIdx leIdx) b2)
                    )

        FEq (EPrim PLt [ a, b ]) (EBool True) ->
            case expandHypFacts ctx b0 of
                Ok ( additional, next ) ->
                    case findHyp goal (additional ++ ctx.hyps) of
                        Just i ->
                            Ok ( i, next )

                        Nothing ->
                            proveStrictInteger ctx a b b0

                Err _ ->
                    proveStrictInteger ctx a b b0

        FEq (EPrim PLe [ a, b ]) (EBool True) ->
            proveLeWithOmega ctx a b b0

        FEq a b ->
            emitLinearEq ctx a b b0

        _ ->
            Err (Failure ("omega cannot handle non-arithmetic goal: " ++ Spec.formulaToString goal))


proveStrictInteger : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveStrictInteger ctx a b b0 =
    -- Reduce `a < b` to `a + 1 <= b` via AxLeSuccToLt!
    emitOmega ctx (FEq (EPrim PLe [ EPrim PAdd [ a, EInt 1 ], b ]) (EBool True)) b0
        |> Result.andThen
            (\( leIdx, b1 ) ->
                emitChecked (NIntAxiom (AxLeSuccToLt a b)) b1
                    |> Result.andThen (\( axIdx, b2 ) -> emitChecked (NModusPonens axIdx leIdx) b2)
            )


proveLeWithOmega : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveLeWithOmega ctx rawA rawB b0 =
    -- First rewrite both sides with equality hyps (`xs == x :: xt`, etc.) and reduce!
    expandHypFacts ctx b0
        |> Result.andThen
            (\( derivedHyps, b1 ) ->
                let
                    ctx2 =
                        { ctx | hyps = derivedHyps ++ ctx.hyps }
                in
                rewriteExprWithEqHyps ctx2.hyps rawA b1
                    |> Result.andThen
                        (\( eqAIdx, a1, b2 ) ->
                            rewriteExprWithEqHyps ctx2.hyps rawB b2
                                |> Result.andThen
                                    (\( eqBIdx, b1Expr, b3 ) ->
                                        let
                                            ( fa, a2 ) =
                                                reduceToNormal b3.prog 150 a1

                                            ( fb, b2Expr ) =
                                                reduceToNormal b3.prog 150 b1Expr
                                        in
                                        emitChecked (NCompute fa 0 a1 a2) b3
                                            |> Result.andThen
                                                (\( redAIdx, b4 ) ->
                                                    emitChecked (NTrans eqAIdx redAIdx) b4
                                                        |> Result.andThen
                                                            (\( fullAIdx, b5 ) ->
                                                                emitChecked (NCompute fb 0 b1Expr b2Expr) b5
                                                                    |> Result.andThen
                                                                        (\( redBIdx, b6 ) ->
                                                                            emitChecked (NTrans eqBIdx redBIdx) b6
                                                                                |> Result.andThen
                                                                                    (\( fullBIdx, b7 ) ->
                                                                                        proveReducedLe ctx2 a2 b2Expr b7
                                                                                            |> Result.andThen
                                                                                                (\( leCoreIdx, b8 ) ->
                                                                                                    -- Transport `a2 <= b2Expr == True` back to `rawA <= rawB == True`
                                                                                                    transportLeEq fullAIdx fullBIdx rawA b2Expr leCoreIdx b8
                                                                                                )
                                                                                    )
                                                                        )
                                                            )
                                                )
                                    )
                        )
            )


transportLeEq : Int -> Int -> Expr -> Expr -> Int -> Builder -> Result ProofError ( Int, Builder )
transportLeEq fullAIdx fullBIdx a1 b2 leCoreIdx b0 =
    emitChecked (NSym fullAIdx) b0
        |> Result.andThen
            (\( symA, b1 ) ->
                emitChecked (NSubst "$la" (FEq (EPrim PLe [ EVar "$la", b2 ]) (EBool True)) symA leCoreIdx) b1
                    |> Result.andThen
                        (\( step1, b2_ ) ->
                            emitChecked (NSym fullBIdx) b2_
                                |> Result.andThen
                                    (\( symB, b3 ) ->
                                        emitChecked (NSubst "$lb" (FEq (EPrim PLe [ a1, EVar "$lb" ]) (EBool True)) symB step1) b3
                                    )
                        )
            )


proveReducedLe : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveReducedLe ctx a b b0 =
    let
        goal =
            FEq (EPrim PLe [ a, b ]) (EBool True)
    in
    trySequence
        [ \() ->
            -- 0. Direct hit in hypotheses
            case findHyp goal ctx.hyps of
                Just idx ->
                    Ok ( idx, b0 )

                Nothing ->
                    Err (Failure "Not direct hyp")
        , \() ->
            -- 1. Pure computation (`0 <= 1`, `3 <= 5`, etc.)
            emitComputeEq 50 (EPrim PLe [ a, b ]) (EBool True) b0
        , \() ->
            -- 2. Linear normalization comparison: `norm(a)` vs `norm(b)`
            emitNormalizeLinear a b0
                |> Result.andThen
                    (\( normAIdx, normA, b1 ) ->
                        emitNormalizeLinear b b1
                            |> Result.andThen
                                (\( normBIdx, normB, b2 ) ->
                                    proveNormalizedLe ctx normA normB b2
                                        |> Result.andThen
                                            (\( normLeIdx, b3 ) ->
                                                transportLeEq normAIdx normBIdx a normB normLeIdx b3
                                            )
                                )
                    )
        , \() ->
            -- 3. Transitivity chain over known `<=` facts in `ctx.hyps`
            proveLeByTransitivity ctx a b b0
        ]


proveNormalizedLe : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveNormalizedLe ctx normA normB b0 =
    let
        ( atomsA, cA ) =
            splitLinearSum normA

        ( atomsB, cB ) =
            splitLinearSum normB
    in
    if normA == normB then
        emitChecked (NIntAxiom (AxLeRefl normA)) b0

    else if atomsA == atomsB && cA <= cB then
        -- Prove `cA <= cB == True` by NCompute, then lift by adding each shared atom via AxLeAddMono!
        liftConstantLe atomsA cA cB normA normB b0

    else if List.isEmpty atomsA && cA <= cB && not (List.isEmpty atomsB) then
        -- Prove `cA <= sum(atomsB) + cB` when every atom in `atomsB` is provably `0 <= atom`!
        proveZeroLeSum atomsB ctx b0
            |> Result.andThen
                (\( sumNonNegIdx, sumExpr, b1 ) ->
                    -- We have `0 <= sumExpr`. Add `cB`: `0 + cB <= sumExpr + cB`, plus `cA <= cB`!
                    if cB == 0 then
                        if cA == 0 then
                            emitLinearEq ctx sumExpr normB b1
                                |> Result.andThen
                                    (\( eqS, b2 ) ->
                                        emitChecked (NSubst "$s" (FEq (EPrim PLe [ EInt 0, EVar "$s" ]) (EBool True)) eqS sumNonNegIdx) b2
                                    )

                        else
                            emitComputeEq 20 (EPrim PLe [ EInt cA, EInt 0 ]) (EBool True) b1
                                |> Result.andThen
                                    (\( cLe0, b2 ) ->
                                        emitChecked (NAndIntro cLe0 sumNonNegIdx) b2
                                            |> Result.andThen (\( conj, b3 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt cA) (EInt 0) sumExpr)) b3 |> Result.andThen (\( tr, b4 ) -> emitChecked (NModusPonens tr conj) b4))
                                            |> Result.andThen
                                                (\( cLeS, b5 ) ->
                                                    emitLinearEq ctx sumExpr normB b5
                                                        |> Result.andThen (\( eqS, b6 ) -> emitChecked (NSubst "$s" (FEq (EPrim PLe [ EInt cA, EVar "$s" ]) (EBool True)) eqS cLeS) b6)
                                                )
                                    )

                    else
                        emitChecked (NIntAxiom (AxLeAddMono (EInt 0) sumExpr (EInt cB))) b1
                            |> Result.andThen (\( axM, b2 ) -> emitChecked (NModusPonens axM sumNonNegIdx) b2)
                            |> Result.andThen
                                (\( addIdx, b3 ) ->
                                    emitComputeEq 20 (EPrim PAdd [ EInt 0, EInt cB ]) (EInt cB) b3
                                        |> Result.andThen (\( zEq, b4 ) -> emitChecked (NSubst "$z" (FEq (EPrim PLe [ EVar "$z", EPrim PAdd [ sumExpr, EInt cB ] ]) (EBool True)) zEq addIdx) b4)
                                        |> Result.andThen
                                            (\( cbLeSum, b5 ) ->
                                                emitComputeEq 20 (EPrim PLe [ EInt cA, EInt cB ]) (EBool True) b5
                                                    |> Result.andThen (\( caLeCb, b6 ) -> emitChecked (NAndIntro caLeCb cbLeSum) b6)
                                                    |> Result.andThen (\( conj, b7 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt cA) (EInt cB) (EPrim PAdd [ sumExpr, EInt cB ]))) b7 |> Result.andThen (\( tr, b8 ) -> emitChecked (NModusPonens tr conj) b8))
                                                    |> Result.andThen
                                                        (\( finIdx, b9 ) ->
                                                            emitLinearEq ctx (EPrim PAdd [ sumExpr, EInt cB ]) normB b9
                                                                |> Result.andThen (\( eqS, b10 ) -> emitChecked (NSubst "$s" (FEq (EPrim PLe [ EInt cA, EVar "$s" ]) (EBool True)) eqS finIdx) b10)
                                                        )
                                            )
                                )
                )

    else
        -- Try subtracting common atoms or checking `ctx.hyps` via normalized edges
        proveLeByTransitivity ctx normA normB b0


liftConstantLe : List Expr -> Int -> Int -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
liftConstantLe atoms cA cB targetA targetB b0 =
    let
        go remaining curL curR curIdx bAcc =
            case remaining of
                [] ->
                    emitLinearEq (emptyCtx bAcc.prog) curL targetA bAcc
                        |> Result.andThen
                            (\( eqL, b1 ) ->
                                emitLinearEq (emptyCtx b1.prog) curR targetB b1
                                    |> Result.andThen
                                        (\( eqR, b2 ) ->
                                            emitChecked (NSubst "$l" (FEq (EPrim PLe [ EVar "$l", curR ]) (EBool True)) eqL curIdx) b2
                                                |> Result.andThen (\( s1, b3 ) -> emitChecked (NSubst "$r" (FEq (EPrim PLe [ targetA, EVar "$r" ]) (EBool True)) eqR s1) b3)
                                        )
                            )

                atom :: rest ->
                    case
                        emitChecked (NIntAxiom (AxLeAddMono curL curR atom)) bAcc
                            |> Result.andThen (\( axM, b1 ) -> emitChecked (NModusPonens axM curIdx) b1)
                    of
                        Err error ->
                            Err error

                        Ok ( idx, next ) ->
                            go rest (EPrim PAdd [ curL, atom ]) (EPrim PAdd [ curR, atom ]) idx next
    in
    emitComputeEq 20 (EPrim PLe [ EInt cA, EInt cB ]) (EBool True) b0
        |> Result.andThen (\( baseIdx, b1 ) -> go atoms (EInt cA) (EInt cB) baseIdx b1)


proveZeroLeSum : List Expr -> ProofCtx -> Builder -> Result ProofError ( Int, Expr, Builder )
proveZeroLeSum atoms ctx b0 =
    let
        -- Prepend to the right-associated sum with monotonicity, then transitivity.
        prepend a ( rIdx, rExpr, b ) =
            let
                sum =
                    EPrim PAdd [ a, rExpr ]

                atLeast =
                    FEq (EPrim PLe [ EVar "$z", sum ]) (EBool True)
            in
            proveAtomNonNeg ctx a b
                |> Result.andThen
                    (\( aIdx, b1 ) ->
                        emitChecked (NIntAxiom (AxLeAddMono (EInt 0) a rExpr)) b1
                            |> Result.andThen (\( ax, next ) -> emitChecked (NModusPonens ax aIdx) next)
                    )
                |> Result.andThen
                    (\( mono, b2 ) ->
                        emitChecked (NIntAxiom (AxAddZeroLeft rExpr)) b2
                            |> Result.andThen (\( zero, next ) -> emitChecked (NSubst "$z" atLeast zero mono) next)
                    )
                |> Result.andThen (\( rLeSum, b3 ) -> emitChecked (NAndIntro rIdx rLeSum) b3)
                |> Result.andThen
                    (\( both, b4 ) ->
                        emitChecked (NIntAxiom (AxLeTrans (EInt 0) rExpr sum)) b4
                            |> Result.andThen (\( ax, next ) -> emitChecked (NModusPonens ax both) next)
                    )
                |> Result.map (\( i, next ) -> ( i, sum, next ))
    in
    case List.reverse atoms of
        [] ->
            emitComputeEq 10 (EPrim PLe [ EInt 0, EInt 0 ]) (EBool True) b0
                |> Result.map (\( idx, b1 ) -> ( idx, EInt 0, b1 ))

        last :: earlier ->
            proveAtomNonNeg ctx last b0
                |> Result.andThen (\( i, b ) -> foldResult prepend ( i, last, b ) earlier)


proveAtomNonNeg : ProofCtx -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveAtomNonNeg ctx atom b0 =
    let
        goal =
            FEq (EPrim PLe [ EInt 0, atom ]) (EBool True)
    in
    case findHyp goal ctx.hyps of
        Just idx ->
            Ok ( idx, b0 )

        Nothing ->
            case atom of
                EApp (EGlobal "List.length") listExpr ->
                    -- Prove `∀xs. 0 <= List.length xs == True` by genuine `NInduct "List"`!
                    proveListLengthNonNeg listExpr b0

                EInt n ->
                    if n >= 0 then
                        emitComputeEq 10 (EPrim PLe [ EInt 0, EInt n ]) (EBool True) b0

                    else
                        Err (Failure ("Negative literal " ++ String.fromInt n ++ " is not >= 0"))

                _ ->
                    proveLeByTransitivity ctx (EInt 0) atom b0


{-| Genuine zero-axiom proof by structural induction on `List` that `0 <= List.length xs == True`!
-}
proveListLengthNonNeg : Expr -> Builder -> Result ProofError ( Int, Builder )
proveListLengthNonNeg listExpr b0 =
    let
        varName =
            "$lenXs"

        body =
            FEq (EPrim PLe [ EInt 0, EApp (EGlobal "List.length") (EVar varName) ]) (EBool True)

        cacheKey =
            "$builtin_list_length_nonneg"

        getForAll bStart =
            case Dict.get cacheKey bStart.lemmaCache of
                Just idx ->
                    Ok ( idx, bStart )

                Nothing ->
                    -- Base: 0 <= List.length [] == True
                    let
                        baseLhs =
                            EPrim PLe [ EInt 0, EApp (EGlobal "List.length") (ECtor "[]" []) ]

                        tExpr =
                            EVar "$lenT"

                        lenT =
                            EApp (EGlobal "List.length") tExpr

                        lenCons =
                            EApp (EGlobal "List.length") (ECtor "::" [ EVar "$lenH", tExpr ])

                        ihFormula =
                            FEq (EPrim PLe [ EInt 0, lenT ]) (EBool True)
                    in
                    emitComputeEq 20 baseLhs (EBool True) bStart
                        |> Result.andThen
                            (\( baseIdx, b1 ) ->
                                emitChecked (NAssume ihFormula) b1
                                    |> Result.andThen
                                        (\( ihIdx, b2 ) ->
                                            -- 0 <= lenT  ==>  0 + 1 <= lenT + 1
                                            emitChecked (NIntAxiom (AxLeAddMono (EInt 0) lenT (EInt 1))) b2
                                                |> Result.andThen (\( axM, b3 ) -> emitChecked (NModusPonens axM ihIdx) b3)
                                                |> Result.andThen
                                                    (\( s1, b4 ) ->
                                                        -- 0 + 1 == 1
                                                        emitComputeEq 10 (EPrim PAdd [ EInt 0, EInt 1 ]) (EInt 1) b4
                                                            |> Result.andThen (\( z1, b5 ) -> emitChecked (NSubst "$x" (FEq (EPrim PLe [ EVar "$x", EPrim PAdd [ lenT, EInt 1 ] ]) (EBool True)) z1 s1) b5)
                                                            |> Result.andThen
                                                                (\( oneLe, b6 ) ->
                                                                    -- 0 <= 1 /\ 1 <= lenT + 1  ==>  0 <= lenT + 1
                                                                    emitComputeEq 10 (EPrim PLe [ EInt 0, EInt 1 ]) (EBool True) b6
                                                                        |> Result.andThen (\( zLe1, b7 ) -> emitChecked (NAndIntro zLe1 oneLe) b7)
                                                                        |> Result.andThen (\( conj, b8 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt 0) (EInt 1) (EPrim PAdd [ lenT, EInt 1 ]))) b8 |> Result.andThen (\( tr, b9 ) -> emitChecked (NModusPonens tr conj) b9))
                                                                        |> Result.andThen
                                                                            (\( zeroLeT1, b10 ) ->
                                                                                -- lenT + 1 == 1 + lenT == List.length (h :: t)
                                                                                emitChecked (NIntAxiom (AxAddComm lenT (EInt 1))) b10
                                                                                    |> Result.andThen
                                                                                        (\( commIdx, b11 ) ->
                                                                                            emitComputeEq 20 (EPrim PAdd [ EInt 1, lenT ]) lenCons b11
                                                                                                |> Result.andThen (\( stepCons, b12 ) -> emitChecked (NTrans commIdx stepCons) b12)
                                                                                                |> Result.andThen (\( eqFin, b13 ) -> emitChecked (NSubst "$r" (FEq (EPrim PLe [ EInt 0, EVar "$r" ]) (EBool True)) eqFin zeroLeT1) b13)
                                                                                                |> Result.andThen
                                                                                                    (\( stepIdx, b14 ) ->
                                                                                                        emitChecked
                                                                                                            (NInduct "List" (Binder varName (Named "List" [ Generic "item" ])) body [ ( "[]", [] ), ( "::", [ "$lenH", "$lenT" ] ) ] [ baseIdx, stepIdx ])
                                                                                                            b14
                                                                                                            |> Result.map (\( faIdx, b15 ) -> ( faIdx, { b15 | lemmaCache = Dict.insert cacheKey faIdx b15.lemmaCache } ))
                                                                                                    )
                                                                                        )
                                                                            )
                                                                )
                                                    )
                                        )
                            )
    in
    getForAll b0
        |> Result.andThen
            (\( faIdx, b1 ) ->
                if Elm.isValue (Spec.program b1.prog) listExpr then
                    emitChecked (NForAllElim listExpr faIdx) b1

                else
                    let
                        ( fuel, val ) =
                            reduceToValue b1.prog 200 listExpr
                    in
                    if Elm.isValue (Spec.program b1.prog) val then
                        emitChecked (NForAllElim val faIdx) b1
                            |> Result.andThen
                                (\( instIdx, b2 ) ->
                                    emitChecked (NCompute 0 fuel val listExpr) b2
                                        |> Result.andThen
                                            (\( eqIdx, b3 ) ->
                                                emitChecked (NSubst "$l" (FEq (EPrim PLe [ EInt 0, EApp (EGlobal "List.length") (EVar "$l") ]) (EBool True)) eqIdx instIdx) b3
                                            )
                                )

                    else
                        Err (Failure ("Cannot instantiate List.length non-negativity on non-value: " ++ Elm.exprToString listExpr))
            )


expandHypFacts : ProofCtx -> Builder -> Result ProofError ( List ( Formula, Int ), Builder )
expandHypFacts ctx b0 =
    let
        -- Only closed kernel rules produce new edges. In particular a
        -- reversed comparison is an equality for BOTH Boolean results.
        reverse ax idx b =
            emitChecked (NIntAxiom ax) b
                |> Result.andThen (\( i, b1 ) -> emitChecked (NSym i) b1)
                |> Result.andThen (\( j, b2 ) -> emitChecked (NTrans j idx) b2)

        imply ax idx b =
            emitChecked (NIntAxiom ax) b
                |> Result.andThen (\( i, b1 ) -> emitChecked (NModusPonens i idx) b1)

        add proof ( collected, b ) =
            case proof b of
                Err _ ->
                    ( collected, b )

                Ok ( idx, next ) ->
                    case Array.get idx next.facts of
                        Nothing ->
                            ( collected, b )

                        Just fact ->
                            ( ( Spec.conclusionOf fact, idx ) :: collected, next )

        derive ( f, idx ) acc =
            case f of
                FEq (EPrim PGe [ x, y ]) (EBool _) ->
                    add (reverse (AxGeToLe x y) idx) acc

                FEq (EPrim PGt [ x, y ]) (EBool _) ->
                    add (reverse (AxGtToLt x y) idx) acc

                _ ->
                    acc

        weaken ( f, idx ) acc =
            case f of
                FEq (EPrim PLe [ x, y ]) (EBool False) ->
                    add (imply (AxNotLeToGt x y) idx) acc

                FEq (EPrim PLt [ x, y ]) (EBool False) ->
                    add (imply (AxNotLtToLe x y) idx) acc

                _ ->
                    acc

        strict ( f, idx ) acc =
            case f of
                FEq (EPrim PLt [ x, y ]) (EBool True) ->
                    acc
                        |> add (imply (AxLtToLeSucc x y) idx)
                        |> add (imply (AxLtToLe x y) idx)

                _ ->
                    acc

        -- Transport each available inequality to the same endpoint
        -- representation used for goals. Retain the original edge as well.
        normalize ( f, idx ) acc =
            case f of
                FEq (EPrim PLe [ x, y ]) (EBool True) ->
                    let
                        ( fx, a ) =
                            reduceToNormal ctx.prog 150 x

                        ( fy, z ) =
                            reduceToNormal ctx.prog 150 y

                        proof b =
                            emitChecked (NCompute 0 fx a x) b
                                |> Result.andThen
                                    (\( ix, b1 ) ->
                                        emitChecked (NCompute 0 fy z y) b1
                                            |> Result.andThen (\( iy, b2 ) -> transportLeEq ix iy a y idx b2)
                                    )
                    in
                    if a == x && z == y then
                        acc

                    else
                        add proof acc

                _ ->
                    acc

        phase transform ( prev, b ) =
            List.foldl transform ( prev, b ) (prev ++ ctx.hyps)
    in
    ( [], b0 )
        |> phase derive
        |> phase weaken
        |> phase strict
        |> phase normalize
        |> Ok


{-| Build adjacency sets once. Enqueue each reachable vertex once and
share the reversed path with its predecessor. Two lists form a FIFO.
-}
proveLeByTransitivity : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveLeByTransitivity ctx start target b0 =
    let
        key =
            Elm.structuralKey

        add ( fact, idx ) graph =
            case fact of
                FEq (EPrim PLe [ x, y ]) (EBool True) ->
                    Dict.update (key x)
                        (\old -> Just (Dict.insert (key y) ( y, idx ) (Maybe.withDefault Dict.empty old)))
                        graph

                _ ->
                    graph

        edges =
            List.foldl add Dict.empty ctx.hyps

        destination =
            key target

        search front back visited =
            case front of
                [] ->
                    if List.isEmpty back then
                        Nothing

                    else
                        search (List.reverse back) [] visited

                ( cur, path ) :: rest ->
                    if cur == destination then
                        Just (List.reverse path)

                    else
                        let
                            enqueue next edge ( queue, seen ) =
                                if Set.member next seen then
                                    ( queue, seen )

                                else
                                    ( ( next, edge :: path ) :: queue, Set.insert next seen )

                            ( pending, known ) =
                                Dict.foldl enqueue ( back, visited ) (Dict.get cur edges |> Maybe.withDefault Dict.empty)
                        in
                        search rest pending known

        chain cur idx remaining b =
            case remaining of
                [] ->
                    Ok ( idx, b )

                ( next, edge ) :: more ->
                    case
                        emitChecked (NAndIntro idx edge) b
                            |> Result.andThen
                                (\( both, b1 ) ->
                                    emitChecked (NIntAxiom (AxLeTrans start cur next)) b1
                                        |> Result.andThen (\( ax, b2 ) -> emitChecked (NModusPonens ax both) b2)
                                )
                    of
                        Err e ->
                            Err e

                        Ok ( i, out ) ->
                            chain next i more out
    in
    case search [ ( key start, [] ) ] [] (Set.singleton (key start)) of
        Nothing ->
            Err (Failure ("omega could not prove: " ++ Elm.exprToString start ++ " <= " ++ Elm.exprToString target))

        Just [] ->
            emitChecked (NIntAxiom (AxLeRefl start)) b0

        Just (( next, idx ) :: rest) ->
            chain next idx rest b0


rewriteExprWithEqHyps : List ( Formula, Int ) -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
rewriteExprWithEqHyps hyps startExpr b0 =
    let
        -- Orient variable equations toward their definitions, and
        -- composite atoms toward simpler terms. Each hypothesis is used
        -- at most once. Revisit earlier equations after a substitution.
        orient left right =
            case ( left, right ) of
                ( EVar v, _ ) ->
                    if Set.member v (Elm.freeVars right) then
                        ( right, left, True )

                    else
                        ( left, right, False )

                ( _, EVar v ) ->
                    if Set.member v (Elm.freeVars left) then
                        ( left, right, False )

                    else
                        ( right, left, True )

                _ ->
                    if String.length (Elm.structuralKey left) < String.length (Elm.structuralKey right) then
                        ( right, left, True )

                    else
                        ( left, right, False )

        go pending skipped current idx builder =
            case pending of
                [] ->
                    Ok ( idx, current, builder )

                (( FEq a b, proof ) as equation) :: rest ->
                    let
                        ( lhs, rhs, flip ) =
                            orient a b
                    in
                    if lhs == rhs || not (containsExpr lhs current) then
                        go rest (equation :: skipped) current idx builder

                    else
                        let
                            marker =
                                freshIdent (Set.union (Elm.freeVars startExpr) (Elm.freeVars current)) "$e"

                            abstract =
                                replaceExprInExpr lhs (EVar marker) current

                            template =
                                FEq startExpr abstract

                            next =
                                Elm.subst marker rhs abstract

                            direction =
                                if flip then
                                    emitChecked (NSym proof) builder

                                else
                                    Ok ( proof, builder )
                        in
                        if abstract == current || not (Elm.withinTermBudget next) then
                            go rest skipped current idx builder

                        else
                            case direction |> Result.andThen (\( i, acc ) -> emitChecked (NSubst marker template i idx) acc) of
                                Ok ( nextIdx, more ) ->
                                    go (List.reverse skipped ++ rest) [] next nextIdx more

                                Err _ ->
                                    go rest skipped current idx builder

                _ :: rest ->
                    go rest skipped current idx builder
    in
    emitChecked (NRefl startExpr) b0
        |> Result.andThen (\( reflIdx, b1 ) -> go hyps [] startExpr reflIdx b1)


{-| Canonical certified normalizer for integer sums & subtractions:
returns `(eqIdx, normExpr, bNext)` where `eqIdx` proves `FEq expr normExpr`
using ONLY `AxAddZeroRight`, `AxAddZeroLeft`, `AxAddComm`, `AxAddAssoc`,
`AxSubAdd`, `AxAddSub`, `AxSubSelf`, `NCompute`, `NTrans`, `NSubst`.
-}
emitNormalizeLinear : Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitNormalizeLinear expr b0 =
    let
        atom () =
            emitChecked (NRefl expr) b0 |> Result.map (\( i, b ) -> ( i, expr, b ))
    in
    case expr of
        EPrim PAdd [ EPrim PSub [ x, y ], z ] ->
            if y == z then
                emitChecked (NIntAxiom (AxSubAdd x y)) b0 |> Result.andThen (continueNormalization x)

            else
                emitNormalizeAdd (EPrim PSub [ x, y ]) z b0

        EPrim PAdd [ y, EPrim PSub [ x, z ] ] ->
            if y == z then
                emitChecked (NIntAxiom (AxAddComm y (EPrim PSub [ x, z ]))) b0
                    |> Result.andThen
                        (\( i, b ) ->
                            emitChecked (NIntAxiom (AxSubAdd x y)) b
                                |> Result.andThen (\( j, next ) -> emitChecked (NTrans i j) next)
                        )
                    |> Result.andThen (continueNormalization x)

            else
                emitNormalizeAdd y (EPrim PSub [ x, z ]) b0

        EPrim PAdd [ a, b ] ->
            emitNormalizeAdd a b b0

        EPrim PSub [ EPrim PAdd [ x, y ], z ] ->
            if y == z then
                emitChecked (NIntAxiom (AxAddSub x y)) b0 |> Result.andThen (continueNormalization x)

            else
                atom ()

        EPrim PSub [ a, b ] ->
            if a == b then
                emitChecked (NIntAxiom (AxSubSelf a)) b0 |> Result.map (\( i, next ) -> ( i, EInt 0, next ))

            else
                atom ()

        _ ->
            atom ()


continueNormalization : Expr -> ( Int, Builder ) -> Result ProofError ( Int, Expr, Builder )
continueNormalization x ( i, b ) =
    emitNormalizeLinear x b
        |> Result.andThen
            (\( j, normalized, next ) ->
                emitChecked (NTrans i j) next |> Result.map (\( k, out ) -> ( k, normalized, out ))
            )


emitNormalizeAdd : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitNormalizeAdd a b b0 =
    emitNormalizeLinear a b0
        |> Result.andThen
            (\( eqA, na, b1 ) ->
                emitNormalizeLinear b b1
                    |> Result.andThen
                        (\( eqB, nb, b2 ) ->
                            emitCongAdd eqA eqB a na b b2
                                |> Result.andThen
                                    (\( congIdx, b3 ) ->
                                        emitMergeNormalizedSums na nb b3
                                            |> Result.andThen
                                                (\( mergeIdx, resExpr, b4 ) ->
                                                    emitChecked (NTrans congIdx mergeIdx) b4
                                                        |> Result.map (\( finIdx, b5 ) -> ( finIdx, resExpr, b5 ))
                                                )
                                    )
                        )
            )


emitCongAdd : Int -> Int -> Expr -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitCongAdd eqA eqB a na b b0 =
    emitChecked (NRefl (EPrim PAdd [ a, b ])) b0
        |> Result.andThen
            (\( r0, b1 ) ->
                emitChecked (NSubst "$a" (FEq (EPrim PAdd [ a, b ]) (EPrim PAdd [ EVar "$a", b ])) eqA r0) b1
                    |> Result.andThen
                        (\( s1, b2 ) ->
                            emitChecked (NSubst "$b" (FEq (EPrim PAdd [ a, b ]) (EPrim PAdd [ na, EVar "$b" ])) eqB s1) b2
                        )
            )


{-| Merge two already-normalized right-associated sorted sums `s1 + s2` into one
canonical sorted right-associated sum with trailing constant (if non-zero),
emitting a certified equality proof `s1 + s2 == merged`.
-}
emitMergeNormalizedSums : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitMergeNormalizedSums s1 s2 b0 =
    case ( s1, s2 ) of
        ( EInt 0, _ ) ->
            emitChecked (NIntAxiom (AxAddZeroLeft s2)) b0
                |> Result.map (\( idx, b1 ) -> ( idx, s2, b1 ))

        ( _, EInt 0 ) ->
            emitChecked (NIntAxiom (AxAddZeroRight s1)) b0
                |> Result.map (\( idx, b1 ) -> ( idx, s1, b1 ))

        ( EInt m, EInt n ) ->
            emitComputeEq 5 (EPrim PAdd [ EInt m, EInt n ]) (EInt (m + n)) b0
                |> Result.map (\( idx, b1 ) -> ( idx, EInt (m + n), b1 ))

        ( EPrim PAdd [ h, t ], _ ) ->
            -- `(h + t) + s2 == h + (t + s2)` via AxAddAssoc, then merge `t + s2`, then insert `h`!
            emitChecked (NIntAxiom (AxAddAssoc h t s2)) b0
                |> Result.andThen
                    (\( assocIdx, b1 ) ->
                        emitMergeNormalizedSums t s2 b1
                            |> Result.andThen
                                (\( restEq, restNorm, b2 ) ->
                                    emitChecked (NRefl h) b2
                                        |> Result.andThen (\( rh, b3 ) -> emitCongAdd rh restEq h h (EPrim PAdd [ t, s2 ]) b3)
                                        |> Result.andThen (\( step1, b4 ) -> emitChecked (NTrans assocIdx step1) b4)
                                        |> Result.andThen
                                            (\( step2, b5 ) ->
                                                emitInsertNormalized h restNorm b5
                                                    |> Result.andThen (\( insEq, finExpr, b6 ) -> emitChecked (NTrans step2 insEq) b6 |> Result.map (\( fin, b7 ) -> ( fin, finExpr, b7 )))
                                            )
                                )
                    )

        _ ->
            emitInsertNormalized s1 s2 b0


emitInsertNormalized : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitInsertNormalized elem target b0 =
    case ( elem, target ) of
        ( EInt 0, _ ) ->
            emitChecked (NIntAxiom (AxAddZeroLeft target)) b0 |> Result.map (\( i, b1 ) -> ( i, target, b1 ))

        ( _, EInt 0 ) ->
            emitChecked (NIntAxiom (AxAddZeroRight elem)) b0 |> Result.map (\( i, b1 ) -> ( i, elem, b1 ))

        ( EInt m, EInt n ) ->
            emitComputeEq 5 (EPrim PAdd [ EInt m, EInt n ]) (EInt (m + n)) b0 |> Result.map (\( i, b1 ) -> ( i, EInt (m + n), b1 ))

        ( EPrim PSub [ x, EInt k ], EInt m ) ->
            if k == m then
                emitChecked (NIntAxiom (AxSubAdd x (EInt k))) b0 |> Result.andThen (continueNormalization x)

            else
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ elem, target ], b1 ))

        ( EInt m, EPrim PSub [ x, EInt k ] ) ->
            if k == m then
                emitChecked (NIntAxiom (AxAddComm (EInt m) (EPrim PSub [ x, EInt k ]))) b0
                    |> Result.andThen (\( cIdx, b1 ) -> emitChecked (NIntAxiom (AxSubAdd x (EInt k))) b1 |> Result.andThen (\( sIdx, b2 ) -> emitChecked (NTrans cIdx sIdx) b2))
                    |> Result.andThen (continueNormalization x)

            else
                emitChecked (NIntAxiom (AxAddComm elem target)) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ target, elem ], b1 ))

        ( _, EPrim PAdd [ h, t ] ) ->
            if compareAtom elem h /= GT then
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ elem, target ], b1 ))

            else
                -- `elem + (h + t) == (elem + h) + t == (h + elem) + t == h + (elem + t)`
                emitChecked (NIntAxiom (AxAddAssoc elem h t)) b0
                    |> Result.andThen (\( a1, b1 ) -> emitChecked (NSym a1) b1)
                    |> Result.andThen
                        (\( revAssoc, b2 ) ->
                            emitChecked (NIntAxiom (AxAddComm elem h)) b2
                                |> Result.andThen (\( comm, b3 ) -> emitChecked (NRefl t) b3 |> Result.andThen (\( rt, b4 ) -> emitCongAdd comm rt (EPrim PAdd [ elem, h ]) (EPrim PAdd [ h, elem ]) t b4))
                                |> Result.andThen (\( s1, b5 ) -> emitChecked (NTrans revAssoc s1) b5)
                                |> Result.andThen
                                    (\( s2, b6 ) ->
                                        emitChecked (NIntAxiom (AxAddAssoc h elem t)) b6
                                            |> Result.andThen (\( a2, b7 ) -> emitChecked (NTrans s2 a2) b7)
                                            |> Result.andThen
                                                (\( swapped, b8 ) ->
                                                    emitInsertNormalized elem t b8
                                                        |> Result.andThen
                                                            (\( recEq, recExpr, b9 ) ->
                                                                emitChecked (NRefl h) b9
                                                                    |> Result.andThen (\( rh, b10 ) -> emitCongAdd rh recEq h h (EPrim PAdd [ elem, t ]) b10)
                                                                    |> Result.andThen (\( finStep, b11 ) -> emitChecked (NTrans swapped finStep) b11)
                                                                    |> Result.map (\( fin, b12 ) -> ( fin, EPrim PAdd [ h, recExpr ], b12 ))
                                                            )
                                                )
                                    )
                        )

        _ ->
            if compareAtom elem target == GT then
                emitChecked (NIntAxiom (AxAddComm elem target)) b0
                    |> Result.map (\( idx, b1 ) -> ( idx, EPrim PAdd [ target, elem ], b1 ))

            else
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0
                    |> Result.map (\( idx, b1 ) -> ( idx, EPrim PAdd [ elem, target ], b1 ))


compareAtom : Expr -> Expr -> Order
compareAtom a b =
    -- Put integer constants LAST (`GT` than any symbolic atom), sort symbolic atoms lexicographically!
    case ( a, b ) of
        ( EInt m, EInt n ) ->
            compare m n

        ( EInt _, _ ) ->
            GT

        ( _, EInt _ ) ->
            LT

        _ ->
            compare (Elm.structuralKey a) (Elm.structuralKey b)


splitLinearSum : Expr -> ( List Expr, Int )
splitLinearSum expr =
    case expr of
        EInt n ->
            ( [], n )

        EPrim PAdd [ h, t ] ->
            let
                ( ts, c ) =
                    splitLinearSum t
            in
            case h of
                EInt m ->
                    ( ts, m + c )

                _ ->
                    ( h :: ts, c )

        _ ->
            ( [ expr ], 0 )


emitLinearEq : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitLinearEq ctx a b b0 =
    let
        rewrite () =
            rewriteExprWithEqHyps ctx.hyps a b0
                |> Result.andThen
                    (\( ia, x, b1 ) ->
                        rewriteExprWithEqHyps ctx.hyps b b1
                            |> Result.andThen
                                (\( ib, y, b2 ) ->
                                    normalizeEquality x y b2
                                        |> Result.andThen (\( mid, b3 ) -> emitChecked (NTrans ia mid) b3)
                                        |> Result.andThen
                                            (\( lhs, b4 ) ->
                                                emitChecked (NSym ib) b4
                                                    |> Result.andThen (\( rhs, b5 ) -> emitChecked (NTrans lhs rhs) b5)
                                            )
                                )
                    )
    in
    case findHyp (FEq a b) ctx.hyps of
        Just idx ->
            Ok ( idx, b0 )

        Nothing ->
            case findHyp (FEq b a) ctx.hyps of
                Just idx ->
                    emitChecked (NSym idx) b0

                Nothing ->
                    if List.isEmpty ctx.hyps || a == b then
                        normalizeEquality a b b0

                    else
                        rewrite () |> resultOrElse (\() -> normalizeEquality a b b0)


normalizeEquality : Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
normalizeEquality a b b0 =
    if a == b then
        emitChecked (NRefl a) b0

    else
        let
            ( fa, aRed ) =
                reduceToNormal b0.prog 200 a

            ( fb, bRed ) =
                reduceToNormal b0.prog 200 b
        in
        emitChecked (NCompute fa 0 a aRed) b0
            |> Result.andThen
                (\( redAIdx, b1 ) ->
                    emitChecked (NCompute fb 0 b bRed) b1
                        |> Result.andThen
                            (\( redBIdx, b2 ) ->
                                emitNormalizeLinear aRed b2
                                    |> Result.andThen
                                        (\( eqA, na, b3 ) ->
                                            emitNormalizeLinear bRed b3
                                                |> Result.andThen
                                                    (\( eqB, nb, b4 ) ->
                                                        if na == nb then
                                                            emitChecked (NTrans redAIdx eqA) b4
                                                                |> Result.andThen
                                                                    (\( aToN, b5 ) ->
                                                                        emitChecked (NTrans redBIdx eqB) b5
                                                                            |> Result.andThen (\( bToN, b6 ) -> emitChecked (NSym bToN) b6)
                                                                            |> Result.andThen (\( nToB, b7 ) -> emitChecked (NTrans aToN nToB) b7)
                                                                    )

                                                        else
                                                            Err (Failure ("Linear normal forms differ: " ++ Elm.exprToString na ++ " /= " ++ Elm.exprToString nb))
                                                    )
                                        )
                            )
                )
