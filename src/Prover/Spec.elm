module Prover.Spec exposing
    ( Formula(..)
    , IntAxiom(..)
    , Rule(..)
    , Theorem
    , admitMeasured
    , assumptionsOf
    , conclusionOf
    , derives
    , formulaFreeVars
    , formulaToString
    , measureObligations
    , programOf
    , replaySteps
    , replayStepsLoop
    , step
    , substFormula
    )

{-| The LCF trusted inference kernel of `elm-prove`.

`Theorem` is opaque: ONLY `Spec.step` can construct a `Theorem`.
There are zero axioms for unproved claims, zero SMT oracles, and zero
external dependencies beyond `Prover.Elm` and `elm/core`.

This module is the permanent human-audited mathematical specification AND
the bootstrap validator that checks `CheckProof.elm`.

-}

import Array exposing (Array)
import Dict exposing (Dict)
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..), Program)
import Set exposing (Set)


{-| Opaque proven judgment: `assumptions ⊢ conclusion` under `program`.
Constructor is intentionally NOT exposed.
-}
type Theorem
    = Theorem
        { program : Program
        , assumptions : List Formula
        , conclusion : Formula
        }


programOf : Theorem -> Program
programOf (Theorem t) =
    t.program


assumptionsOf : Theorem -> List Formula
assumptionsOf (Theorem t) =
    t.assumptions


conclusionOf : Theorem -> Formula
conclusionOf (Theorem t) =
    t.conclusion


type Formula
    = FTrue
    | FFalse
    | FEq Expr Expr
    | FEval Expr Expr
    | FNot Formula
    | FAnd Formula Formula
    | FOr Formula Formula
    | FImplies Formula Formula
    | FForAll String Formula
    | FExists String Formula


{-| Minimal, human-auditable exact algebraic axioms for Elm's 53-bit `Int`
and boolean equality reflection.
-}
type IntAxiom
    = AxAddZeroRight Expr
    | AxAddZeroLeft Expr
    | AxAddComm Expr Expr
    | AxAddAssoc Expr Expr Expr
    | AxSubSelf Expr
    | AxSubAdd Expr Expr
    | AxAddSub Expr Expr
    | AxLeRefl Expr
    | AxLeTrans Expr Expr Expr
    | AxLeAntisym Expr Expr
    | AxLeAddMono Expr Expr Expr
    | AxLeAddCancel Expr Expr Expr
    | AxLtToLeSucc Expr Expr
    | AxLeSuccToLt Expr Expr
    | AxLtToLe Expr Expr
    | AxNotLeToGt Expr Expr
    | AxNotLtToLe Expr Expr
    | AxGtToLt Expr Expr
    | AxGeToLe Expr Expr
    | AxEqBoolTrue Expr Expr
    | AxEqBoolFalse Expr Expr
    | AxEqBoolRefl Expr
    | AxNotBool Expr


type Rule
    = RTrueIntro
    | RAssume Formula
    | RDischarge Formula
    | RModusPonens
    | RAndIntro
    | RAndLeft
    | RAndRight
    | ROrLeft Formula
    | ROrRight Formula
    | ROrElim
    | RNotIntro Formula
    | RNotElim
    | RExFalso Formula
    | RRefl Expr
    | RSym
    | RTrans
    | RStepTotal Expr
    | RStepRaw Expr
    | REvalRefl Expr
    | REvalTrans
    | RSubst String Formula
    | RCtorDisj
    | RCtorInj Int
    | RForAllIntro String
    | RForAllElim Expr
    | RExistsIntro Expr String Formula
    | RInduct String String Formula (List ( String, List String ))
    | RNatInduct String Formula
    | RBoolCases Expr
    | RIntAxiom IntAxiom


mkThm : Program -> List Formula -> Formula -> Theorem
mkThm prog hyps concl =
    Theorem { program = prog, assumptions = dedup hyps, conclusion = concl }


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


removeFormula : Formula -> List Formula -> List Formula
removeFormula target =
    List.filter (\f -> f /= target)


sameProgram : Program -> List Theorem -> Bool
sameProgram prog thms =
    List.all (\t -> programOf t == prog) thms


{-| The single LCF primitive inference function.
Every valid theorem in `elm-prove` is produced by composing calls to `step`.
-}
step : Program -> Rule -> List Theorem -> Maybe Theorem
step prog rule premises =
    if not (sameProgram prog premises) then
        Nothing

    else
        case ( rule, premises ) of
            ( RTrueIntro, [] ) ->
                Just (mkThm prog [] FTrue)

            ( RAssume p, [] ) ->
                Just (mkThm prog [ p ] p)

            ( RDischarge p, [ Theorem t ] ) ->
                Just (mkThm prog (removeFormula p t.assumptions) (FImplies p t.conclusion))

            ( RModusPonens, [ Theorem imp, Theorem arg ] ) ->
                case imp.conclusion of
                    FImplies p q ->
                        if p == arg.conclusion then
                            Just (mkThm prog (imp.assumptions ++ arg.assumptions) q)

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RAndIntro, [ Theorem a, Theorem b ] ) ->
                Just (mkThm prog (a.assumptions ++ b.assumptions) (FAnd a.conclusion b.conclusion))

            ( RAndLeft, [ Theorem t ] ) ->
                case t.conclusion of
                    FAnd p _ ->
                        Just (mkThm prog t.assumptions p)

                    _ ->
                        Nothing

            ( RAndRight, [ Theorem t ] ) ->
                case t.conclusion of
                    FAnd _ q ->
                        Just (mkThm prog t.assumptions q)

                    _ ->
                        Nothing

            ( ROrLeft q, [ Theorem a ] ) ->
                Just (mkThm prog a.assumptions (FOr a.conclusion q))

            ( ROrRight p, [ Theorem b ] ) ->
                Just (mkThm prog b.assumptions (FOr p b.conclusion))

            ( ROrElim, [ Theorem disj, Theorem leftImp, Theorem rightImp ] ) ->
                case ( disj.conclusion, leftImp.conclusion, rightImp.conclusion ) of
                    ( FOr p q, FImplies p1 r1, FImplies q1 r2 ) ->
                        if p == p1 && q == q1 && r1 == r2 then
                            Just (mkThm prog (disj.assumptions ++ leftImp.assumptions ++ rightImp.assumptions) r1)

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RNotIntro p, [ Theorem t ] ) ->
                case t.conclusion of
                    FImplies p1 FFalse ->
                        if p == p1 then
                            Just (mkThm prog t.assumptions (FNot p))

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RNotElim, [ Theorem np, Theorem p ] ) ->
                case np.conclusion of
                    FNot p1 ->
                        if p1 == p.conclusion then
                            Just (mkThm prog (np.assumptions ++ p.assumptions) FFalse)

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RExFalso q, [ Theorem t ] ) ->
                if t.conclusion == FFalse then
                    Just (mkThm prog t.assumptions q)

                else
                    Nothing

            ( RRefl e, [] ) ->
                Just (mkThm prog [] (FEq e e))

            ( RSym, [ Theorem t ] ) ->
                case t.conclusion of
                    FEq a b ->
                        Just (mkThm prog t.assumptions (FEq b a))

                    _ ->
                        Nothing

            ( RTrans, [ Theorem t1, Theorem t2 ] ) ->
                case ( t1.conclusion, t2.conclusion ) of
                    ( FEq a b, FEq b2 c ) ->
                        if b == b2 then
                            Just (mkThm prog (t1.assumptions ++ t2.assumptions) (FEq a c))

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RStepTotal e, [] ) ->
                Elm.stepTotal prog e
                    |> Maybe.map (\e2 -> mkThm prog [] (FEq e e2))

            ( RStepRaw e, [] ) ->
                Elm.stepRaw prog e
                    |> Maybe.map (\e2 -> mkThm prog [] (FEval e e2))

            ( REvalRefl e, [] ) ->
                Just (mkThm prog [] (FEval e e))

            ( REvalTrans, [ Theorem t1, Theorem t2 ] ) ->
                case ( t1.conclusion, t2.conclusion ) of
                    ( FEval a b, FEval b2 c ) ->
                        if b == b2 then
                            Just (mkThm prog (t1.assumptions ++ t2.assumptions) (FEval a c))

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RSubst var tmpl, [ Theorem eqThm, Theorem bodyThm ] ) ->
                case eqThm.conclusion of
                    FEq a b ->
                        if substFormula var a tmpl == bodyThm.conclusion then
                            Just (mkThm prog (eqThm.assumptions ++ bodyThm.assumptions) (substFormula var b tmpl))

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RCtorDisj, [ Theorem t ] ) ->
                case t.conclusion of
                    FEq a b ->
                        if Elm.headsDistinct a b then
                            Just (mkThm prog t.assumptions FFalse)

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RCtorInj idx, [ Theorem t ] ) ->
                case t.conclusion of
                    FEq (ECtor c1 args1) (ECtor c2 args2) ->
                        if c1 == c2 && List.length args1 == List.length args2 then
                            Maybe.map2 (\x y -> mkThm prog t.assumptions (FEq x y))
                                (getAt idx args1)
                                (getAt idx args2)

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RForAllIntro x, [ Theorem t ] ) ->
                let
                    freeInHyps =
                        List.any (\h -> Set.member x (formulaFreeVars h)) t.assumptions
                in
                if freeInHyps then
                    Nothing

                else
                    Just (mkThm prog t.assumptions (FForAll x t.conclusion))

            ( RForAllElim e, [ Theorem t ] ) ->
                case t.conclusion of
                    FForAll x body ->
                        if Elm.isTotalExpr prog e then
                            Just (mkThm prog t.assumptions (substFormula x e body))

                        else
                            Nothing

                    _ ->
                        Nothing

            ( RExistsIntro e x body, [ Theorem t ] ) ->
                if Elm.isTotalExpr prog e && t.conclusion == substFormula x e body then
                    Just (mkThm prog t.assumptions (FExists x body))

                else
                    Nothing

            ( RInduct typeName varName body ctorVars, branchThms ) ->
                checkStructuralInduction prog typeName varName body ctorVars branchThms

            ( RNatInduct varName body, [ Theorem baseThm, Theorem stepThm ] ) ->
                let
                    baseExpected =
                        substFormula varName (EInt 0) body

                    stepExpected =
                        substFormula varName (EPrim PAdd [ EVar varName, EInt 1 ]) body

                    nonNegHyp =
                        FEq (EPrim PLe [ EInt 0, EVar varName ]) (EBool True)

                    stepHyps =
                        stepThm.assumptions
                            |> removeFormula body
                            |> removeFormula nonNegHyp

                    varLeaks =
                        List.any (\h -> Set.member varName (formulaFreeVars h)) stepHyps
                            || List.any (\h -> Set.member varName (formulaFreeVars h)) baseThm.assumptions
                in
                if baseThm.conclusion == baseExpected && stepThm.conclusion == stepExpected && not varLeaks then
                    Just
                        (mkThm prog
                            (baseThm.assumptions ++ stepHyps)
                            (FForAll varName (FImplies nonNegHyp body))
                        )

                else
                    Nothing

            ( RBoolCases bExpr, [ Theorem tTrue, Theorem tFalse ] ) ->
                if Elm.isTotalExpr prog bExpr && tTrue.conclusion == tFalse.conclusion then
                    let
                        hypsT =
                            removeFormula (FEq bExpr (EBool True)) tTrue.assumptions

                        hypsF =
                            removeFormula (FEq bExpr (EBool False)) tFalse.assumptions
                    in
                    Just (mkThm prog (hypsT ++ hypsF) tTrue.conclusion)

                else
                    Nothing

            ( RIntAxiom ax, [] ) ->
                Just (mkThm prog [] (intAxiomFormula ax))

            _ ->
                Nothing


checkStructuralInduction :
    Program
    -> String
    -> String
    -> Formula
    -> List ( String, List String )
    -> List Theorem
    -> Maybe Theorem
checkStructuralInduction prog typeName varName body ctorVars branchThms =
    case Dict.get typeName prog.types of
        Nothing ->
            Nothing

        Just typeDecl ->
            if List.length typeDecl.ctors /= List.length ctorVars || List.length typeDecl.ctors /= List.length branchThms then
                Nothing

            else
                checkBranches prog varName body typeDecl.ctors ctorVars branchThms []


checkBranches :
    Program
    -> String
    -> Formula
    -> List Elm.CtorDecl
    -> List ( String, List String )
    -> List Theorem
    -> List Formula
    -> Maybe Theorem
checkBranches prog varName body ctors ctorVars thms accHyps =
    case ( ctors, ctorVars, thms ) of
        ( [], [], [] ) ->
            Just (mkThm prog accHyps (FForAll varName body))

        ( ctor :: restCtors, ( cName, vars ) :: restVars, (Theorem br) :: restThms ) ->
            let
                distinctVars =
                    Set.size (Set.fromList vars) == List.length vars

                patternExpr =
                    ECtor ctor.name (List.map EVar vars)

                expectedConcl =
                    substFormula varName patternExpr body

                ihFormulas =
                    ctor.recFields
                        |> List.filterMap (\i -> getAt i vars)
                        |> List.map (\v -> substFormula varName (EVar v) body)

                remainingHyps =
                    List.foldl removeFormula br.assumptions ihFormulas

                varSet =
                    Set.fromList vars

                leaks =
                    List.any (\h -> not (Set.isEmpty (Set.intersect varSet (formulaFreeVars h)))) remainingHyps
                        || List.any (\v -> v /= varName && Set.member v (formulaFreeVars body)) vars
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
                checkBranches prog varName body restCtors restVars restThms (accHyps ++ remainingHyps)

            else
                Nothing

        _ ->
            Nothing


intAxiomFormula : IntAxiom -> Formula
intAxiomFormula ax =
    case ax of
        AxAddZeroRight x ->
            FEq (EPrim PAdd [ x, EInt 0 ]) x

        AxAddZeroLeft x ->
            FEq (EPrim PAdd [ EInt 0, x ]) x

        AxAddComm x y ->
            FEq (EPrim PAdd [ x, y ]) (EPrim PAdd [ y, x ])

        AxAddAssoc x y z ->
            FEq (EPrim PAdd [ EPrim PAdd [ x, y ], z ]) (EPrim PAdd [ x, EPrim PAdd [ y, z ] ])

        AxSubSelf x ->
            FEq (EPrim PSub [ x, x ]) (EInt 0)

        AxSubAdd x y ->
            FEq (EPrim PAdd [ EPrim PSub [ x, y ], y ]) x

        AxAddSub x y ->
            FEq (EPrim PSub [ EPrim PAdd [ x, y ], y ]) x

        AxLeRefl x ->
            FEq (EPrim PLe [ x, x ]) (EBool True)

        AxLeTrans x y z ->
            FImplies
                (FAnd (FEq (EPrim PLe [ x, y ]) (EBool True)) (FEq (EPrim PLe [ y, z ]) (EBool True)))
                (FEq (EPrim PLe [ x, z ]) (EBool True))

        AxLeAntisym x y ->
            FImplies
                (FAnd (FEq (EPrim PLe [ x, y ]) (EBool True)) (FEq (EPrim PLe [ y, x ]) (EBool True)))
                (FEq x y)

        AxLeAddMono x y c ->
            FImplies
                (FEq (EPrim PLe [ x, y ]) (EBool True))
                (FEq (EPrim PLe [ EPrim PAdd [ x, c ], EPrim PAdd [ y, c ] ]) (EBool True))

        AxLeAddCancel x y c ->
            FImplies
                (FEq (EPrim PLe [ EPrim PAdd [ x, c ], EPrim PAdd [ y, c ] ]) (EBool True))
                (FEq (EPrim PLe [ x, y ]) (EBool True))

        AxLtToLeSucc x y ->
            FImplies
                (FEq (EPrim PLt [ x, y ]) (EBool True))
                (FEq (EPrim PLe [ EPrim PAdd [ x, EInt 1 ], y ]) (EBool True))

        AxLeSuccToLt x y ->
            FImplies
                (FEq (EPrim PLe [ EPrim PAdd [ x, EInt 1 ], y ]) (EBool True))
                (FEq (EPrim PLt [ x, y ]) (EBool True))

        AxLtToLe x y ->
            FImplies
                (FEq (EPrim PLt [ x, y ]) (EBool True))
                (FEq (EPrim PLe [ x, y ]) (EBool True))

        AxNotLeToGt x y ->
            FImplies
                (FEq (EPrim PLe [ x, y ]) (EBool False))
                (FEq (EPrim PLt [ y, x ]) (EBool True))

        AxNotLtToLe x y ->
            FImplies
                (FEq (EPrim PLt [ x, y ]) (EBool False))
                (FEq (EPrim PLe [ y, x ]) (EBool True))

        AxGtToLt x y ->
            FEq (EPrim PGt [ x, y ]) (EPrim PLt [ y, x ])

        AxGeToLe x y ->
            FEq (EPrim PGe [ x, y ]) (EPrim PLe [ y, x ])

        AxEqBoolTrue a b ->
            FImplies (FEq (EPrim PEq [ a, b ]) (EBool True)) (FEq a b)

        AxEqBoolFalse a b ->
            FImplies (FEq (EPrim PEq [ a, b ]) (EBool False)) (FNot (FEq a b))

        AxEqBoolRefl a ->
            FEq (EPrim PEq [ a, a ]) (EBool True)

        AxNotBool b ->
            FEq (EPrim PNot [ EPrim PNot [ b ] ]) b


{-| Compute the exact LCF proof obligations required to certify a non-structural
recursive function `funcName` via `measureExpr`. Returns `Nothing` if `funcName`
is missing, has a mutual recursion cycle, mentions itself in `measureExpr`, or
has an escaping/under-applied self-reference.
-}
measureObligations : Program -> String -> Expr -> Maybe (List Formula)
measureObligations prog funcName measureExpr =
    case Dict.get funcName prog.funcs of
        Nothing ->
            Nothing

        Just func ->
            if Elm.hasMutualCycle prog func || Set.member funcName (Elm.freeVars measureExpr) then
                Nothing

            else
                collectCallSites funcName (List.length func.params) (Set.fromList func.params) [] [] func.body
                    |> Maybe.map
                        (List.map
                            (\( extraVars, conds, callArgs ) ->
                                let
                                    newMeasure =
                                        Elm.substMany (List.map2 Tuple.pair func.params callArgs) measureExpr

                                    nonNeg =
                                        FEq (EPrim PLe [ EInt 0, measureExpr ]) (EBool True)

                                    strictDec =
                                        FEq (EPrim PLt [ newMeasure, measureExpr ]) (EBool True)

                                    bodyFormula =
                                        List.foldr FImplies (FAnd nonNeg strictDec) conds
                                in
                                List.foldr FForAll bodyFormula (func.params ++ extraVars)
                            )
                        )


{-| Certify a non-structural recursive function as total (`isTotal = True`)
using opaque `Theorem` proofs discharging EVERY recursive call obligation
computed directly by `measureObligations`.
-}
admitMeasured : Program -> String -> Expr -> List Theorem -> Maybe Program
admitMeasured prog funcName measureExpr proofThms =
    case ( Dict.get funcName prog.funcs, measureObligations prog funcName measureExpr ) of
        ( Just func, Just obligations ) ->
            if List.length obligations /= List.length proofThms || not (sameProgram prog proofThms) then
                Nothing

            else
                let
                    matches expected (Theorem thm) =
                        List.isEmpty thm.assumptions && thm.conclusion == expected
                in
                if List.all identity (List.map2 matches obligations proofThms) then
                    Just (Elm.addFunc { func | isTotal = True } prog)

                else
                    Nothing

        _ ->
            Nothing


collectCallSites :
    String
    -> Int
    -> Set String
    -> List String
    -> List Formula
    -> Expr
    -> Maybe (List ( List String, List Formula, List Expr ))
collectCallSites target arity avoid extraVars conds expr =
    let
        go =
            collectCallSites target arity avoid extraVars conds

        goAll xs =
            List.foldr
                (\e acc ->
                    Maybe.map2 (++) (go e) acc
                )
                (Just [])
                xs
    in
    case expr of
        EVar name ->
            if name == target then
                Nothing

            else
                Just []

        EInt _ ->
            Just []

        EBool _ ->
            Just []

        EString _ ->
            Just []

        EChar _ ->
            Just []

        EUnit ->
            Just []

        ECtor _ args ->
            goAll args

        ERecord fields ->
            goAll (List.map Tuple.second fields)

        EAccess r _ ->
            go r

        EUpdate r fields ->
            Maybe.map2 (++) (go r) (goAll (List.map Tuple.second fields))

        ELam x body ->
            if x == target then
                Just []

            else
                collectCallSites target arity (Set.insert x avoid) (extraVars ++ [ x ]) conds body

        ELet x rhs body ->
            if x == target then
                go rhs

            else
                Maybe.map2 (++)
                    (go rhs)
                    (collectCallSites target arity (Set.insert x avoid) (extraVars ++ [ x ]) (conds ++ [ FEq (EVar x) rhs ]) body)

        EIf c t f ->
            Maybe.map3 (\a b d -> a ++ b ++ d)
                (go c)
                (collectCallSites target arity avoid extraVars (conds ++ [ FEq c (EBool True) ]) t)
                (collectCallSites target arity avoid extraVars (conds ++ [ FEq c (EBool False) ]) f)

        ECase scrut arms ->
            let
                goArm ( pat, body ) =
                    let
                        ( patExpr, patVars, nextAvoid ) =
                            patternToExpr avoid pat
                    in
                    if List.member target patVars then
                        Just []

                    else
                        collectCallSites target
                            arity
                            nextAvoid
                            (extraVars ++ patVars)
                            (conds ++ [ FEq scrut patExpr ])
                            body
            in
            Maybe.map2 (++)
                (go scrut)
                (List.foldr (\arm acc -> Maybe.map2 (++) (goArm arm) acc) (Just []) arms)

        EPrim _ args ->
            goAll args

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollSpecApp expr
            in
            case head of
                EVar name ->
                    if name == target then
                        if arity > 0 && List.length args >= arity then
                            goAll args
                                |> Maybe.map (\nested -> ( extraVars, conds, List.take arity args ) :: nested)

                        else
                            Nothing

                    else
                        goAll args

                _ ->
                    Maybe.map2 (++) (go head) (goAll args)


unrollSpecApp : Expr -> ( Expr, List Expr )
unrollSpecApp expr =
    let
        go e acc =
            case e of
                EApp f a ->
                    go f (a :: acc)

                _ ->
                    ( e, acc )
    in
    go expr []


patternToExpr : Set String -> Pattern -> ( Expr, List String, Set String )
patternToExpr avoid pat =
    case pat of
        PWild ->
            let
                w =
                    freshFormulaVar avoid "_w"
            in
            ( EVar w, [ w ], Set.insert w avoid )

        PVar x ->
            ( EVar x, [ x ], Set.insert x avoid )

        PInt n ->
            ( EInt n, [], avoid )

        PBool b ->
            ( EBool b, [], avoid )

        PString s ->
            ( EString s, [], avoid )

        PChar c ->
            ( EChar c, [], avoid )

        PUnit ->
            ( EUnit, [], avoid )

        PAs inner x ->
            let
                ( e, vs, av ) =
                    patternToExpr (Set.insert x avoid) inner
            in
            ( e, x :: vs, av )

        PCtor c pats ->
            let
                ( es, vs, av ) =
                    List.foldl
                        (\p ( eAcc, vAcc, avAcc ) ->
                            let
                                ( e1, v1, av1 ) =
                                    patternToExpr avAcc p
                            in
                            ( eAcc ++ [ e1 ], vAcc ++ v1, av1 )
                        )
                        ( [], [], avoid )
                        pats
            in
            ( ECtor c es, vs, av )


{-| Replay an untrusted list of primitive LCF steps `(rule, premiseIndices)`
strictly through `Spec.step`. Returns the final opaque `Theorem`.
-}
replaySteps : Program -> List ( Rule, List Int ) -> Maybe Theorem
replaySteps prog steps =
    replayStepsLoop prog steps Array.empty Nothing


replayStepsLoop : Program -> List ( Rule, List Int ) -> Array Theorem -> Maybe Theorem -> Maybe Theorem
replayStepsLoop prog remaining table last =
    case remaining of
        [] ->
            last

        ( rule, idxs ) :: rest ->
            lookupAll idxs table
                |> Maybe.andThen (\prems -> step prog rule prems)
                |> Maybe.andThen (\thm -> replayStepsLoop prog rest (Array.push thm table) (Just thm))


{-| Pure boolean derivability predicate defined directly in terms of `replaySteps`:
True iff the primitive step list produces a closed `Theorem` matching `goal`.
-}
derives : Program -> Formula -> List ( Rule, List Int ) -> Bool
derives prog goal steps =
    case replaySteps prog steps of
        Just thm ->
            List.isEmpty (assumptionsOf thm) && conclusionOf thm == goal

        Nothing ->
            False


lookupAll : List Int -> Array a -> Maybe (List a)
lookupAll idxs arr =
    case idxs of
        [] ->
            Just []

        i :: rest ->
            Array.get i arr
                |> Maybe.andThen
                    (\x ->
                        lookupAll rest arr |> Maybe.map (\xs -> x :: xs)
                    )


formulaFreeVars : Formula -> Set String
formulaFreeVars formula =
    case formula of
        FTrue ->
            Set.empty

        FFalse ->
            Set.empty

        FEq a b ->
            Set.union (Elm.freeVars a) (Elm.freeVars b)

        FEval a b ->
            Set.union (Elm.freeVars a) (Elm.freeVars b)

        FNot p ->
            formulaFreeVars p

        FAnd p q ->
            Set.union (formulaFreeVars p) (formulaFreeVars q)

        FOr p q ->
            Set.union (formulaFreeVars p) (formulaFreeVars q)

        FImplies p q ->
            Set.union (formulaFreeVars p) (formulaFreeVars q)

        FForAll x p ->
            Set.remove x (formulaFreeVars p)

        FExists x p ->
            Set.remove x (formulaFreeVars p)


substFormula : String -> Expr -> Formula -> Formula
substFormula target rep formula =
    substFormulaEnv (Dict.singleton target rep) formula


substFormulaEnv : Dict String Expr -> Formula -> Formula
substFormulaEnv env formula =
    let
        envFree =
            Dict.values env
                |> List.foldl (\v acc -> Set.union (Elm.freeVars v) acc) Set.empty

        substE e =
            Elm.substMany (Dict.toList env) e
    in
    case formula of
        FTrue ->
            FTrue

        FFalse ->
            FFalse

        FEq a b ->
            FEq (substE a) (substE b)

        FEval a b ->
            FEval (substE a) (substE b)

        FNot p ->
            FNot (substFormulaEnv env p)

        FAnd p q ->
            FAnd (substFormulaEnv env p) (substFormulaEnv env q)

        FOr p q ->
            FOr (substFormulaEnv env p) (substFormulaEnv env q)

        FImplies p q ->
            FImplies (substFormulaEnv env p) (substFormulaEnv env q)

        FForAll x p ->
            let
                envWithout =
                    Dict.remove x env
            in
            if Dict.isEmpty envWithout then
                formula

            else if Set.member x envFree then
                let
                    fresh =
                        freshFormulaVar (Set.union envFree (formulaFreeVars p) |> Set.insert x) x
                in
                FForAll fresh (substFormulaEnv (Dict.insert x (EVar fresh) envWithout) p)

            else
                FForAll x (substFormulaEnv envWithout p)

        FExists x p ->
            let
                envWithout =
                    Dict.remove x env
            in
            if Dict.isEmpty envWithout then
                formula

            else if Set.member x envFree then
                let
                    fresh =
                        freshFormulaVar (Set.union envFree (formulaFreeVars p) |> Set.insert x) x
                in
                FExists fresh (substFormulaEnv (Dict.insert x (EVar fresh) envWithout) p)

            else
                FExists x (substFormulaEnv envWithout p)


freshFormulaVar : Set String -> String -> String
freshFormulaVar avoid base =
    if Set.member base avoid then
        Set.foldl
            (\s acc ->
                if String.length s >= String.length acc then
                    s ++ "_"

                else
                    acc
            )
            (base ++ "_")
            avoid

    else
        base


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


formulaToString : Formula -> String
formulaToString formula =
    case formula of
        FTrue ->
            "True"

        FFalse ->
            "False"

        FEq a b ->
            Elm.exprToString a ++ " == " ++ Elm.exprToString b

        FEval a b ->
            Elm.exprToString a ++ " ⇓ " ++ Elm.exprToString b

        FNot p ->
            "not (" ++ formulaToString p ++ ")"

        FAnd p q ->
            "(" ++ formulaToString p ++ " /\\ " ++ formulaToString q ++ ")"

        FOr p q ->
            "(" ++ formulaToString p ++ " \\/ " ++ formulaToString q ++ ")"

        FImplies p q ->
            "(" ++ formulaToString p ++ " => " ++ formulaToString q ++ ")"

        FForAll x p ->
            "(∀" ++ x ++ ". " ++ formulaToString p ++ ")"

        FExists x p ->
            "(∃" ++ x ++ ". " ++ formulaToString p ++ ")"
