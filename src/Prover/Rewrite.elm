module Prover.Rewrite exposing (Source(..), containsExpr, emitComputeEq, emitSimplifySelfEqs, findAddSubSubterm, findSelfEqSubterm, replaceExprInExpr, rewriteAll)

{-| Construct equality and substitution proofs from checked nodes.
-}

import Prover.Build exposing (Builder, emitChecked, firstJust, foldResult, freshIdent, maybeOrElse, reduceToNormal)
import Prover.Check as Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Expr(..), PrimOp(..))
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..))
import Prover.Verification exposing (ProofError(..))
import Set


{-| A rewrite first specializes the subgoal, then reconstructs the original
goal in reverse order. A reduction on either side also needs a transitivity
step. Store those steps explicitly so simp, rewrite and search share the same
proof and do not consume the JavaScript stack per equality.
-}
type Pending
    = Substitute Int String Formula
    | Transport Int Int


type Source
    = Hypotheses
    | Explicit


rewriteAll :
    Source
    -> List ( Int, Expr, Expr )
    -> (Bool -> Formula -> Builder -> Result ProofError ( Int, Builder ))
    -> Formula
    -> Builder
    -> Result ProofError ( Int, Builder )
rewriteAll source equalities prove goal builder =
    let
        attempt equality state =
            case ( source, prepare equality state ) of
                ( Hypotheses, Err _ ) ->
                    Ok state

                ( _, result ) ->
                    result

        restore frame ( i, b ) =
            case frame of
                Substitute eq x template ->
                    emitChecked (NSym eq) b
                        |> Result.andThen (\( sym, next ) -> emitChecked (NSubst x template sym i) next)

                Transport left right ->
                    emitChecked (NTrans left i) b
                        |> Result.andThen (\( middle, next ) -> emitChecked (NTrans middle right) next)

        finish ( subgoal, pending, b ) =
            prove (not (List.isEmpty pending)) subgoal b
                |> Result.andThen (\proof -> foldResult restore proof pending)
    in
    foldResult attempt ( goal, [], builder ) equalities
        |> Result.andThen finish


type alias State =
    ( Formula, List Pending, Builder )


prepare : ( Int, Expr, Expr ) -> State -> Result ProofError State
prepare ( eq, lhs, rhs ) (( goal, pending, builder ) as original) =
    let
        x =
            freshIdent (Set.union (Spec.formulaFreeVars goal) (Elm.freeVars rhs)) "$rw"

        template target =
            let
                body =
                    replaceExprInFormula lhs (EVar x) target
            in
            if Set.member x (Spec.formulaFreeVars body) && Spec.substFormula x lhs body == target then
                Just body

            else
                Nothing

        apply body frames b =
            let
                next =
                    Spec.substFormula x rhs body
            in
            if Spec.withinFormulaBudget next then
                Ok ( next, Substitute eq x body :: frames, b )

            else
                Err (Failure "Rewrite exceeds the checked expression budget")

        reduce expr =
            let
                ( fuel, result ) =
                    reduceUntilContains builder.prog 400 lhs expr
            in
            if containsExpr lhs result then
                ( fuel, result )

            else
                ( 0, expr )

        simplify a b =
            emitSimplifySelfEqsStop (Just lhs) 500 a builder
                |> Result.andThen
                    (\( left, l, next ) ->
                        emitSimplifySelfEqsStop (Just lhs) 500 b next
                            |> Result.andThen
                                (\( right, r, out ) ->
                                    case template (FEq l r) of
                                        Nothing ->
                                            Ok original

                                        Just body ->
                                            emitChecked (NSym right) out
                                                |> Result.andThen (\( sym, end ) -> apply body (Transport left sym :: pending) end)
                                )
                    )
    in
    case ( template goal, goal ) of
        ( Just body, _ ) ->
            apply body pending builder

        ( Nothing, FEq a b ) ->
            let
                ( fuelA, l ) =
                    reduce a

                ( fuelB, r ) =
                    reduce b
            in
            case template (FEq l r) of
                Just body ->
                    emitChecked (NCompute fuelA 0 a l) builder
                        |> Result.andThen
                            (\( left, next ) ->
                                emitChecked (NCompute 0 fuelB r b) next
                                    |> Result.andThen (\( right, end ) -> apply body (Transport left right :: pending) end)
                            )

                Nothing ->
                    simplify a b

        ( Nothing, _ ) ->
            Ok original


reduceUntilContains : Spec.Environment -> Int -> Expr -> Expr -> ( Int, Expr )
reduceUntilContains prog maxFuel needle start =
    let
        go used cur =
            if containsExpr needle cur || used >= maxFuel then
                ( used, cur )

            else
                case Check.boundedStep Elm.stepTotal prog cur of
                    Nothing ->
                        ( used, cur )

                    Just next ->
                        go (used + 1) next
    in
    go 0 start


emitComputeEq : Int -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitComputeEq maxFuel lhs rhs b0 =
    if lhs == rhs then
        emitChecked (NRefl lhs) b0

    else
        let
            ( fuelL, lEnd ) =
                reduceToNormal b0.prog maxFuel lhs

            ( fuelR, rEnd ) =
                reduceToNormal b0.prog maxFuel rhs
        in
        if Elm.equivalent lEnd rEnd then
            emitChecked (NCompute fuelL fuelR lhs rhs) b0

        else
            -- Also simplify any symbolic self-equalities `(x == x)` via certified `AxEqBoolRefl` + further reduction!
            case ( emitSimplifySelfEqs maxFuel lhs b0, True ) of
                ( Ok ( eqL, lFin, b1 ), _ ) ->
                    case emitSimplifySelfEqs maxFuel rhs b1 of
                        Ok ( eqR, rFin, b2 ) ->
                            if Elm.equivalent lFin rFin then
                                emitChecked (NSym eqR) b2
                                    |> Result.andThen (\( symR, b3 ) -> emitChecked (NTrans eqL symR) b3)

                            else
                                Err
                                    (Failure
                                        ("Terms did not reduce to equal values within "
                                            ++ String.fromInt maxFuel
                                            ++ " steps: `"
                                            ++ Elm.exprToString lFin
                                            ++ "` /= `"
                                            ++ Elm.exprToString rFin
                                            ++ "`"
                                        )
                                    )

                        Err err ->
                            Err err

                ( Err err, _ ) ->
                    Err err


emitSimplifySelfEqs : Int -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitSimplifySelfEqs maxFuel startExpr b0 =
    emitSimplifySelfEqsStop Nothing maxFuel startExpr b0


emitSimplifySelfEqsStop : Maybe Expr -> Int -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitSimplifySelfEqsStop maybeStop maxFuel startExpr b0 =
    let
        stepReduce prog cur =
            case maybeStop of
                Just needle ->
                    reduceUntilContains prog maxFuel needle cur

                Nothing ->
                    reduceToNormal prog maxFuel cur

        hitStop e =
            case maybeStop of
                Just needle ->
                    containsExpr needle e

                Nothing ->
                    False

        go budget cur curEqIdx bAcc =
            let
                ( fuel, red ) =
                    stepReduce bAcc.prog cur
            in
            emitChecked (NCompute fuel 0 cur red) bAcc
                |> Result.andThen
                    (\( stepEq, b1 ) ->
                        emitChecked (NTrans curEqIdx stepEq) b1
                            |> Result.andThen
                                (\( accEq, b2 ) ->
                                    if budget <= 0 || hitStop red then
                                        Ok ( accEq, red, b2 )

                                    else
                                        case findSelfEqSubterm red of
                                            Just x ->
                                                let
                                                    target =
                                                        EPrim PEq [ x, x ]

                                                    nextRed =
                                                        replaceExprInExpr target (EBool True) red

                                                    tmpl =
                                                        FEq startExpr (replaceExprInExpr target (EVar "$eqr") red)
                                                in
                                                emitChecked (NIntAxiom (AxEqBoolRefl x)) b2
                                                    |> Result.andThen (\( axIdx, b3 ) -> emitChecked (NSubst "$eqr" tmpl axIdx accEq) b3)
                                                    |> Result.andThen (\( nextEq, b4 ) -> go (budget - 1) nextRed nextEq b4)

                                            Nothing ->
                                                case findAddSubSubterm red of
                                                    Just ( x, k ) ->
                                                        let
                                                            target =
                                                                EPrim PSub [ EPrim PAdd [ x, k ], k ]

                                                            nextRed =
                                                                replaceExprInExpr target x red

                                                            tmpl =
                                                                FEq startExpr (replaceExprInExpr target (EVar "$asub") red)
                                                        in
                                                        emitChecked (NIntAxiom (AxAddSub x k)) b2
                                                            |> Result.andThen (\( axIdx, b3 ) -> emitChecked (NSubst "$asub" tmpl axIdx accEq) b3)
                                                            |> Result.andThen (\( nextEq, b4 ) -> go (budget - 1) nextRed nextEq b4)

                                                    Nothing ->
                                                        Ok ( accEq, red, b2 )
                                )
                    )
    in
    emitChecked (NRefl startExpr) b0
        |> Result.andThen (\( r0, b1 ) -> go 24 startExpr r0 b1)


findSelfEqSubterm : Expr -> Maybe Expr
findSelfEqSubterm expr =
    case expr of
        EPrim PEq [ a, b ] ->
            if a == b then
                Just a

            else
                findSelfEqSubterm a |> maybeOrElse (\() -> findSelfEqSubterm b)

        ECtor _ args ->
            firstJust findSelfEqSubterm args

        ERecord fs ->
            firstJust (\( _, v ) -> findSelfEqSubterm v) fs

        EAccess r _ ->
            findSelfEqSubterm r

        EUpdate r fs ->
            findSelfEqSubterm r |> maybeOrElse (\() -> firstJust (\( _, v ) -> findSelfEqSubterm v) fs)

        ELam _ b ->
            findSelfEqSubterm b

        EApp f a ->
            findSelfEqSubterm f |> maybeOrElse (\() -> findSelfEqSubterm a)

        ELet _ _ rhs b ->
            findSelfEqSubterm rhs |> maybeOrElse (\() -> findSelfEqSubterm b)

        EIf c t f ->
            findSelfEqSubterm c |> maybeOrElse (\() -> findSelfEqSubterm t) |> maybeOrElse (\() -> findSelfEqSubterm f)

        ECase s arms ->
            findSelfEqSubterm s |> maybeOrElse (\() -> firstJust (\( _, b ) -> findSelfEqSubterm b) arms)

        EPrim _ args ->
            firstJust findSelfEqSubterm args

        _ ->
            Nothing


findAddSubSubterm : Expr -> Maybe ( Expr, Expr )
findAddSubSubterm expr =
    case expr of
        EPrim PSub [ EPrim PAdd [ x, k1 ], k2 ] ->
            if k1 == k2 then
                Just ( x, k1 )

            else
                findAddSubSubterm x |> maybeOrElse (\() -> findAddSubSubterm k1) |> maybeOrElse (\() -> findAddSubSubterm k2)

        ECtor _ args ->
            firstJust findAddSubSubterm args

        ERecord fs ->
            firstJust (\( _, v ) -> findAddSubSubterm v) fs

        EAccess r _ ->
            findAddSubSubterm r

        EUpdate r fs ->
            findAddSubSubterm r |> maybeOrElse (\() -> firstJust (\( _, v ) -> findAddSubSubterm v) fs)

        ELam _ b ->
            findAddSubSubterm b

        EApp f a ->
            findAddSubSubterm f |> maybeOrElse (\() -> findAddSubSubterm a)

        ELet _ _ rhs b ->
            findAddSubSubterm rhs |> maybeOrElse (\() -> findAddSubSubterm b)

        EIf c t f ->
            findAddSubSubterm c |> maybeOrElse (\() -> findAddSubSubterm t) |> maybeOrElse (\() -> findAddSubSubterm f)

        ECase s arms ->
            findAddSubSubterm s |> maybeOrElse (\() -> firstJust (\( _, b ) -> findAddSubSubterm b) arms)

        EPrim _ args ->
            firstJust findAddSubSubterm args

        _ ->
            Nothing


containsExpr : Expr -> Expr -> Bool
containsExpr needle hay =
    let
        free =
            Elm.freeVars needle

        under x body =
            not (Set.member x free) && go body

        inList xs =
            if xs == needle then
                True

            else
                case xs of
                    ECtor "::" [ h, tail ] ->
                        if go h then
                            True

                        else
                            inList tail

                    _ ->
                        go xs

        go expr =
            if expr == needle then
                True

            else
                case expr of
                    ECtor "::" [ _, _ ] ->
                        inList expr

                    ECtor _ args ->
                        List.any go args

                    ERecord fs ->
                        List.any (Tuple.second >> go) fs

                    EAccess r _ ->
                        go r

                    EUpdate r fs ->
                        go r || List.any (Tuple.second >> go) fs

                    ELam x b ->
                        under x b

                    EApp f a ->
                        go f || go a

                    ELet x _ rhs b ->
                        go rhs || under x b

                    EIf c t f ->
                        go c || go t || go f

                    ECase s arms ->
                        go s || List.any (\( p, b ) -> Set.isEmpty (Set.intersect free (Elm.patternVars p)) && go b) arms

                    EPrim _ args ->
                        List.any go args

                    _ ->
                        False
    in
    go hay


replaceExprInExpr : Expr -> Expr -> Expr -> Expr
replaceExprInExpr needle rep expr =
    let
        -- Abstract the free occurrences first. The shared substitution
        -- routine then freshens binders that might capture the replacement.
        free =
            Elm.freeVars needle

        marker =
            freshIdent (Set.union free (Elm.freeVars expr)) "$replace"

        under x b =
            if Set.member x free then
                b

            else
                go b

        inList reversed xs =
            if xs == needle then
                Elm.listFrom (List.reverse reversed) (EVar marker)

            else
                case xs of
                    ECtor "::" [ h, tail ] ->
                        inList (go h :: reversed) tail

                    _ ->
                        Elm.listFrom (List.reverse reversed) (go xs)

        arm ( p, b ) =
            if Set.isEmpty (Set.intersect free (Elm.patternVars p)) then
                ( p, go b )

            else
                ( p, b )

        go current =
            if current == needle then
                EVar marker

            else
                case current of
                    ECtor "::" [ _, _ ] ->
                        inList [] current

                    ECtor c args ->
                        ECtor c (List.map go args)

                    ERecord fs ->
                        ERecord (List.map (Tuple.mapSecond go) fs)

                    EAccess r f ->
                        EAccess (go r) f

                    EUpdate r fs ->
                        EUpdate (go r) (List.map (Tuple.mapSecond go) fs)

                    ELam x b ->
                        ELam x (under x b)

                    EApp f a ->
                        EApp (go f) (go a)

                    ELet x signature rhs b ->
                        ELet x signature (go rhs) (under x b)

                    EIf c t f ->
                        EIf (go c) (go t) (go f)

                    ECase s arms ->
                        ECase (go s) (List.map arm arms)

                    EPrim op args ->
                        EPrim op (List.map go args)

                    _ ->
                        current

        template =
            go expr
    in
    if template == expr then
        expr

    else
        Elm.subst marker rep template


replaceExprInFormula : Expr -> Expr -> Formula -> Formula
replaceExprInFormula needle rep formula =
    case formula of
        FTrue ->
            FTrue

        FFalse ->
            FFalse

        FEq a b ->
            FEq (replaceExprInExpr needle rep a) (replaceExprInExpr needle rep b)

        FReach _ _ ->
            formula

        FEval a b ->
            FEval (replaceExprInExpr needle rep a) (replaceExprInExpr needle rep b)

        FNot p ->
            FNot (replaceExprInFormula needle rep p)

        FAnd p q ->
            FAnd (replaceExprInFormula needle rep p) (replaceExprInFormula needle rep q)

        FOr p q ->
            FOr (replaceExprInFormula needle rep p) (replaceExprInFormula needle rep q)

        FImplies p q ->
            FImplies (replaceExprInFormula needle rep p) (replaceExprInFormula needle rep q)

        FForAll x p ->
            if Set.member x.name (Elm.freeVars needle) then
                formula

            else
                FForAll x (replaceExprInFormula needle rep p)

        FExists x p ->
            if Set.member x.name (Elm.freeVars needle) then
                formula

            else
                FExists x (replaceExprInFormula needle rep p)
