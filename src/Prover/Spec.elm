module Prover.Spec exposing
    ( Descent(..)
    , Formula(..)
    , IntAxiom(..)
    , Rule(..)
    , Theorem
    , admitMeasured
    , assumptionsOf
    , bindAll
    , checkFormula
    , closed
    , collectCallSites
    , conclusionOf
    , contractSites
    , derives
    , formulaFreeVars
    , formulaToString
    , functionParams
    , inductionHypotheses
    , measureObligations
    , operational
    , patternToExpr
    , programOf
    , prove
    , replaySteps
    , replayStepsLoop
    , step
    , substFormula
    )

{-| The LCF trusted inference kernel of `elm-prove`.

`Theorem` is opaque: ONLY `Spec.step` can construct a `Theorem`.
There are zero axioms for unproved claims, zero SMT oracles, and zero
external dependencies beyond the core semantics, types and elm/core.

This module is the permanent human-audited mathematical specification AND
the bootstrap validator that checks `CheckProof.elm`.

-}

import Array exposing (Array)
import Dict exposing (Dict)
import Prover.Elm as Elm exposing (Binder, Expr(..), Pattern(..), PrimOp(..), Program, Sort(..))
import Prover.Typing as Typing
import Set exposing (Set)


{-| Opaque proven judgment: `assumptions ⊢ conclusion` under `program`.
Constructor is intentionally NOT exposed.
-}
type Theorem
    = Theorem
        { program : Program
        , assumptions : Assumptions
        , context : Typing.Context
        , conclusion : Tree
        }


programOf : Theorem -> Program
programOf (Theorem t) =
    t.program


assumptionsOf : Theorem -> List Formula
assumptionsOf (Theorem t) =
    Dict.values t.assumptions


conclusionOf : Theorem -> Formula
conclusionOf (Theorem t) =
    materialize True t.conclusion


type Formula
    = FTrue
    | FFalse
    | FEq Expr Expr
    | FEval Expr Expr
    | FReach Expr Expr
    | FNot Formula
    | FAnd Formula Formula
    | FOr Formula Formula
    | FImplies Formula Formula
    | FForAll Binder Formula
    | FExists Binder Formula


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
    | RDelta Expr
    | REvalRefl Expr
    | REvalTrans
    | RFinish
    | RSubst String Formula
    | RCtorDisj
    | RCtorInj Int
    | RForAllIntro Binder
    | RForAllElim Expr
    | RExistsIntro Expr Binder Formula
    | RInduct String Binder Formula (List ( String, List String ))
    | RNatInduct String Formula
    | RBoolCases Expr
    | RIntAxiom IntAxiom


type alias Assumptions =
    Dict String Formula


{-| Discharge logical assumptions and all local value dependencies, even
if a variable has disappeared from the conclusion during elimination.
-}
closed : Formula -> Theorem -> Bool
closed goal (Theorem t) =
    Dict.isEmpty t.assumptions && Dict.isEmpty t.context && t.conclusion == tree goal && not (containsOperational False goal) && checkFormula t.program [] goal == Ok Dict.empty


operational : Formula -> Bool
operational =
    containsOperational True


containsOperational : Bool -> Formula -> Bool
containsOperational includeEval formula =
    let
        go =
            containsOperational includeEval
    in
    case formula of
        FReach _ _ ->
            True

        FEval _ _ ->
            includeEval

        FAnd p q ->
            go p || go q

        FOr p q ->
            go p || go q

        FImplies p q ->
            go p || go q

        FNot p ->
            go p

        FForAll _ p ->
            go p

        FExists _ p ->
            go p

        _ ->
            False


formulaKey : Formula -> String
formulaKey formula =
    let
        pair tag a b =
            tag ++ String.fromInt (String.length a) ++ ":" ++ a ++ b

        binary tag p q =
            pair tag (formulaKey p) (formulaKey q)

        terms tag a b =
            pair tag (Elm.structuralKey a) (Elm.structuralKey b)

        quant tag x body =
            pair tag (pair "v" x.name (Elm.sortKey x.sort)) (formulaKey body)
    in
    case formula of
        FTrue ->
            "t"

        FFalse ->
            "f"

        FEq a b ->
            terms "=" a b

        FEval a b ->
            terms "e" a b

        FReach a b ->
            terms "r" a b

        FAnd p q ->
            binary "&" p q

        FOr p q ->
            binary "|" p q

        FImplies p q ->
            binary ">" p q

        FNot p ->
            "!" ++ formulaKey p

        FForAll x p ->
            quant "A" x p

        FExists x p ->
            quant "E" x p


removeFormula : Formula -> Assumptions -> Assumptions
removeFormula target =
    Dict.remove (formulaKey target)


sameProgram : Program -> List Theorem -> Bool
sameProgram prog thms =
    List.all (\t -> programOf t == prog) thms


{-| An introduction may refer to the same conclusion twice. Intern equal
children at that boundary and retain a single edge for repeated conjunctions.
No other rule duplicates a premise implicitly. Antecedents of implications,
negations and existential bodies are supplied explicitly by the certificate.
-}
type Tree
    = Leaf Formula
    | Twice Tree
    | Both Tree Tree
    | Either Tree Tree
    | Given Formula Tree
    | All Binder Tree


both : Tree -> Tree -> Tree
both a b =
    if a == b then
        Twice a

    else
        Both a b


tree : Formula -> Tree
tree f =
    case f of
        FAnd p q ->
            both (tree p) (tree q)

        FOr p q ->
            Either (tree p) (tree q)

        FImplies p q ->
            Given p (tree q)

        FForAll x p ->
            All x (tree p)

        _ ->
            Leaf f


{-| Only the public observer needs both edges. Type checking, operational
restrictions and free-variable collection need each identical child once.
-}
materialize : Bool -> Tree -> Formula
materialize expand t =
    let
        visit =
            materialize expand
    in
    case t of
        Leaf f ->
            f

        Twice p ->
            let
                child =
                    visit p
            in
            if expand then
                FAnd child child

            else
                child

        Both p q ->
            FAnd (visit p) (visit q)

        Either p q ->
            FOr (visit p) (visit q)

        Given p q ->
            FImplies p (visit q)

        All x p ->
            FForAll x (visit p)


{-| Bound the size and nesting of the compact traversal, including graphs
whose unequal children still have a large common subgraph.
-}
withinBudget : Int -> Int -> Tree -> Int
withinBudget depth left t =
    if depth <= 0 || left <= 0 then
        0

    else
        let
            visit =
                withinBudget (depth - 1)
        in
        case t of
            Both a b ->
                visit (visit (left - 1) a) b

            Either a b ->
                visit (visit (left - 1) a) b

            Twice a ->
                visit (left - 1) a

            All _ a ->
                visit (left - 1) a

            Given _ a ->
                visit (left - 1) a

            Leaf _ ->
                left - 1


{-| Rename bound occurrences apart before solving the joint constraints.
The fresh names are disjoint from all free names of the input.
-}
checkFormula : Program -> List Typing.Context -> Formula -> Result String Typing.Context
checkFormula prog contexts formula =
    let
        avoid =
            Set.union (formulaFreeVars formula) (Set.fromList (List.concatMap Dict.keys contexts))

        go path locals f =
            let
                binary p q =
                    Result.map2 (++) (go (path ++ "l") locals p) (go (path ++ "r") locals q)

                terms a b =
                    let
                        sort =
                            Generic ("=" ++ path)

                        lower =
                            Elm.substMany (Dict.toList locals)
                    in
                    if Elm.withinTermBudget a && Elm.withinTermBudget b && Elm.safeArithmetic prog a && Elm.safeArithmetic prog b then
                        Ok [ ( lower a, sort ), ( lower b, sort ) ]

                    else
                        Err "Unsafe arithmetic or expression exceeds the checked reduction budget"

                quant x p =
                    let
                        v =
                            freshFormulaVar avoid ("$:" ++ path)
                    in
                    if validBinder prog x && not (Dict.member x.name locals) then
                        go (path ++ "q") (Dict.insert x.name (EVar v) locals) p
                            |> Result.map ((::) ( EVar v, Typing.rigid x.sort ))

                    else
                        Err ("Invalid binder " ++ x.name)
            in
            case f of
                FTrue ->
                    Ok []

                FFalse ->
                    Ok []

                FEq a b ->
                    terms a b

                FEval a b ->
                    if Elm.isValue prog b then
                        terms a b

                    else
                        Err "Evaluation requires a value endpoint"

                FReach a b ->
                    terms a b

                FAnd p q ->
                    binary p q

                FOr p q ->
                    binary p q

                FImplies p q ->
                    binary p q

                FNot p ->
                    go path locals p

                FForAll x p ->
                    quant x p

                FExists x p ->
                    quant x p
    in
    go "" Dict.empty formula
        |> Result.andThen (Typing.judge prog contexts)
        |> Result.map (Dict.filter (\x _ -> Set.member x avoid))


validBinder : Program -> Binder -> Bool
validBinder prog binder =
    Elm.variable binder.name && not (Dict.member binder.name prog.funcs) && Typing.validate prog binder.sort


bindAll : Program -> Typing.Context -> List String -> Formula -> Formula
bindAll prog types names body =
    let
        inferred =
            checkFormula prog [ types ] body |> Result.withDefault Dict.empty

        wrap name =
            FForAll (Binder name (Dict.get name types |> Maybe.withDefault (Dict.get name inferred |> Maybe.withDefault (Generic ("_" ++ name)))))
    in
    List.foldr wrap body names


{-| In a pointwise equality of strict applications a common argument
can be specialized even when its termination is unknown. Evaluation in
both expressions first forces exactly that argument. If it returns, the
universal theorem applies to its value. This congruence does not apply
to witnesses, operational claims, or arbitrary logical formulas.
-}
strictEquality : Program -> String -> Formula -> Bool
strictEquality prog x body =
    let
        strict expr =
            case expr of
                EApp fn arg ->
                    if arg == EVar x then
                        Elm.isValue prog fn && not (Set.member x (Elm.freeVars fn))

                    else
                        strict fn && not (Set.member x (Elm.freeVars arg))

                _ ->
                    False
    in
    case body of
        FEq a b ->
            strict a && strict b

        _ ->
            False


permittedInstance : Bool -> Program -> Binder -> Expr -> Formula -> Bool
permittedInstance universal prog binder expr body =
    validBinder prog binder
        && (Elm.isValue prog expr
                || (not (operational body)
                        && (Elm.isTotalExpr prog expr || (universal && strictEquality prog binder.name body))
                   )
           )


ruleContext : Program -> Rule -> List Theorem -> Maybe Typing.Context
ruleContext prog rule premises =
    let
        contexts =
            List.map (\(Theorem th) -> th.context) premises

        terms ts =
            Typing.judge prog contexts ts |> Result.toMaybe

        formula f =
            checkFormula prog contexts f |> Result.toMaybe

        term e =
            terms [ ( e, Generic "term" ) ]

        generalize binder context =
            if validBinder prog binder then
                Typing.judge prog [ context ] [ ( EVar binder.name, Typing.rigid binder.sort ) ]
                    |> Result.map (Dict.remove binder.name)
                    |> Result.toMaybe

            else
                Nothing
    in
    case ( rule, premises ) of
        ( RAssume p, _ ) ->
            formula p

        ( RDischarge p, _ ) ->
            formula p

        ( ROrLeft p, _ ) ->
            formula p

        ( ROrRight p, _ ) ->
            formula p

        ( RExFalso p, _ ) ->
            formula p

        ( RRefl e, _ ) ->
            term e

        ( RStepTotal e, _ ) ->
            term e

        ( RDelta e, _ ) ->
            term e

        ( RStepRaw e, _ ) ->
            term e

        ( REvalRefl e, _ ) ->
            term e

        ( RSubst x tmpl, [ Theorem eq, _ ] ) ->
            case eq.conclusion of
                Leaf (FEq _ b) ->
                    if Elm.variable x && not (operational tmpl) then
                        formula (substFormula x b tmpl)

                    else
                        Nothing

                _ ->
                    Nothing

        ( RForAllIntro binder, [ Theorem th ] ) ->
            generalize binder th.context

        ( RExistsIntro e binder body, [ _ ] ) ->
            if permittedInstance False prog binder e body then
                checkFormula prog contexts (FExists binder body)
                    |> Result.andThen (\ctx -> Typing.judge prog [ ctx ] [ ( e, Typing.rigid binder.sort ) ])
                    |> Result.andThen (\ctx -> checkFormula prog [ ctx ] (substFormula binder.name e body))
                    |> Result.toMaybe

            else
                Nothing

        ( RInduct tn binder body vars, _ ) ->
            if tn /= Typing.typeName binder.sort || not (validBinder prog binder && Typing.inhabited prog binder.sort) then
                Nothing

            else
                let
                    branch ( name, fields ) (Theorem br) =
                        let
                            ctor =
                                ECtor name (List.map EVar fields)
                        in
                        Typing.judge prog [ br.context ] [ ( ctor, Typing.rigid binder.sort ) ]
                            |> Result.map (\ctx -> List.foldl Dict.remove ctx fields)
                in
                List.map2 branch vars premises
                    |> List.foldr (Result.map2 (::)) (Ok [])
                    |> Result.andThen (\ctxs -> checkFormula prog ctxs (FForAll binder body))
                    |> Result.toMaybe

        ( RNatInduct x _, _ ) ->
            terms [ ( EVar x, Typing.int ) ] |> Maybe.andThen (generalize (Binder x Typing.int))

        ( RBoolCases b, _ ) ->
            terms [ ( b, Typing.bool ) ]

        ( RIntAxiom ax, _ ) ->
            checkedAxiom prog ax

        _ ->
            terms []


step : Program -> Rule -> List Theorem -> Maybe Theorem
step prog rule premises =
    if sameProgram prog premises then
        case ruleContext prog rule premises |> Maybe.andThen (\context -> inferRule prog context rule premises) of
            Just (Theorem t) ->
                if withinBudget 512 65536 t.conclusion > 0 then
                    Just (Theorem t)

                else
                    Nothing

            Nothing ->
                Nothing

    else
        Nothing


make : Program -> Typing.Context -> Assumptions -> Tree -> Theorem
make prog context assumptions conclusion =
    Theorem { program = prog, context = context, assumptions = assumptions, conclusion = conclusion }


inferRule : Program -> Typing.Context -> Rule -> List Theorem -> Maybe Theorem
inferRule prog context rule premises =
    let
        build =
            make prog context

        mkThm hyps f =
            build hyps (tree f)
    in
    case ( rule, premises ) of
        ( RTrueIntro, [] ) ->
            Just (mkThm Dict.empty FTrue)

        ( RAssume p, [] ) ->
            Just (mkThm (Dict.singleton (formulaKey p) p) p)

        ( RDischarge p, [ Theorem t ] ) ->
            Just (build (removeFormula p t.assumptions) (Given p t.conclusion))

        ( RModusPonens, [ Theorem imp, Theorem arg ] ) ->
            case imp.conclusion of
                Given p q ->
                    if tree p == arg.conclusion then
                        Just (build (Dict.union imp.assumptions arg.assumptions) q)

                    else
                        Nothing

                _ ->
                    Nothing

        ( RAndIntro, [ Theorem a, Theorem b ] ) ->
            Just (build (Dict.union a.assumptions b.assumptions) (both a.conclusion b.conclusion))

        ( RAndLeft, [ Theorem t ] ) ->
            case t.conclusion of
                Both p _ ->
                    Just (build t.assumptions p)

                Twice p ->
                    Just (build t.assumptions p)

                _ ->
                    Nothing

        ( RAndRight, [ Theorem t ] ) ->
            case t.conclusion of
                Both _ q ->
                    Just (build t.assumptions q)

                Twice q ->
                    Just (build t.assumptions q)

                _ ->
                    Nothing

        ( ROrLeft q, [ Theorem a ] ) ->
            Just (build a.assumptions (Either a.conclusion (tree q)))

        ( ROrRight p, [ Theorem b ] ) ->
            Just (build b.assumptions (Either (tree p) b.conclusion))

        ( ROrElim, [ Theorem disj, Theorem leftImp, Theorem rightImp ] ) ->
            case ( disj.conclusion, leftImp.conclusion, rightImp.conclusion ) of
                ( Either p q, Given p1 r1, Given q1 r2 ) ->
                    if p == tree p1 && q == tree q1 && r1 == r2 then
                        Just (build (Dict.union disj.assumptions (Dict.union leftImp.assumptions rightImp.assumptions)) r1)

                    else
                        Nothing

                _ ->
                    Nothing

        ( RNotIntro p, [ Theorem t ] ) ->
            case t.conclusion of
                Given p1 (Leaf FFalse) ->
                    if p == p1 then
                        Just (mkThm t.assumptions (FNot p))

                    else
                        Nothing

                _ ->
                    Nothing

        ( RNotElim, [ Theorem np, Theorem p ] ) ->
            case np.conclusion of
                Leaf (FNot p1) ->
                    if tree p1 == p.conclusion then
                        Just (mkThm (Dict.union np.assumptions p.assumptions) FFalse)

                    else
                        Nothing

                _ ->
                    Nothing

        ( RExFalso q, [ Theorem t ] ) ->
            if t.conclusion == Leaf FFalse then
                Just (mkThm t.assumptions q)

            else
                Nothing

        ( RRefl e, [] ) ->
            Just (mkThm Dict.empty (FEq e e))

        ( RSym, [ Theorem t ] ) ->
            case t.conclusion of
                Leaf (FEq a b) ->
                    Just (mkThm t.assumptions (FEq b a))

                _ ->
                    Nothing

        ( RTrans, [ Theorem t1, Theorem t2 ] ) ->
            case ( t1.conclusion, t2.conclusion ) of
                ( Leaf (FEq a b), Leaf (FEq b2 c) ) ->
                    if Elm.equivalent b b2 then
                        Just (mkThm (Dict.union t1.assumptions t2.assumptions) (FEq a c))

                    else
                        Nothing

                _ ->
                    Nothing

        ( RStepTotal e, [] ) ->
            Elm.stepTotal prog e
                |> Maybe.map (\e2 -> mkThm Dict.empty (FEq e e2))

        -- A finite, deterministic CBV transition preserves contextual
        -- equality even when no termination proof exists. Unlike stepTotal
        -- this cannot skip evaluation of a single non-value argument.
        ( RDelta e, [] ) ->
            Elm.stepRaw prog e |> Maybe.map (\next -> mkThm Dict.empty (FEq e next))

        ( RStepRaw e, [] ) ->
            Elm.stepRaw prog e
                |> Maybe.map (\e2 -> mkThm Dict.empty (FReach e e2))

        ( REvalRefl e, [] ) ->
            Just (mkThm Dict.empty (FReach e e))

        ( REvalTrans, [ Theorem t1, Theorem t2 ] ) ->
            case ( t1.conclusion, t2.conclusion ) of
                ( Leaf (FReach a b), Leaf (FReach b2 c) ) ->
                    if b == b2 then
                        Just (mkThm (Dict.union t1.assumptions t2.assumptions) (FReach a c))

                    else
                        Nothing

                _ ->
                    Nothing

        ( RFinish, [ Theorem t ] ) ->
            case t.conclusion of
                Leaf (FReach a b) ->
                    if Elm.isValue prog b then
                        Just (mkThm t.assumptions (FEval a b))

                    else
                        Nothing

                _ ->
                    Nothing

        ( RSubst var tmpl, [ Theorem eqThm, Theorem bodyThm ] ) ->
            case eqThm.conclusion of
                Leaf (FEq a b) ->
                    if tree (substFormula var a tmpl) == bodyThm.conclusion then
                        Just (mkThm (Dict.union eqThm.assumptions bodyThm.assumptions) (substFormula var b tmpl))

                    else
                        Nothing

                _ ->
                    Nothing

        ( RCtorDisj, [ Theorem t ] ) ->
            case t.conclusion of
                Leaf (FEq a b) ->
                    if Elm.headsDistinct a b && defined prog a && defined prog b then
                        Just (mkThm t.assumptions FFalse)

                    else
                        Nothing

                _ ->
                    Nothing

        ( RCtorInj idx, [ Theorem t ] ) ->
            case t.conclusion of
                Leaf (FEq (ECtor c1 args1) (ECtor c2 args2)) ->
                    if c1 == c2 && List.length args1 == List.length args2 && List.all (defined prog) args1 && List.all (defined prog) args2 then
                        Maybe.map2 (\x y -> mkThm t.assumptions (FEq x y))
                            (getAt idx args1)
                            (getAt idx args2)

                    else
                        Nothing

                _ ->
                    Nothing

        ( RForAllIntro x, [ Theorem t ] ) ->
            let
                freeInHyps =
                    List.any (\h -> Set.member x.name (formulaFreeVars h)) (Dict.values t.assumptions)
            in
            if freeInHyps then
                Nothing

            else
                Just (build t.assumptions (All x t.conclusion))

        ( RForAllElim e, [ Theorem t ] ) ->
            case t.conclusion of
                All x body ->
                    if permittedInstance True prog x e (materialize False body) then
                        Typing.specialize (Dict.isEmpty t.assumptions) prog context x.sort e
                            |> Result.andThen
                                (\( ctx, specialize ) ->
                                    let
                                        applied =
                                            substTree specialize (Dict.singleton x.name e) body
                                    in
                                    checkFormula prog [ ctx ] (materialize False applied)
                                        |> Result.map (\checked -> make prog checked t.assumptions applied)
                                )
                            |> Result.toMaybe

                    else
                        Nothing

                _ ->
                    Nothing

        ( RExistsIntro e x body, [ Theorem t ] ) ->
            if t.conclusion == tree (substFormula x.name e body) then
                Just (mkThm t.assumptions (FExists x body))

            else
                Nothing

        ( RInduct typeName varName body ctorVars, branchThms ) ->
            checkStructuralInduction prog context typeName varName body ctorVars branchThms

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
                    List.any (\h -> Set.member varName (formulaFreeVars h)) (Dict.values stepHyps)
                        || List.any (\h -> Set.member varName (formulaFreeVars h)) (Dict.values baseThm.assumptions)
            in
            if baseThm.conclusion == tree baseExpected && stepThm.conclusion == tree stepExpected && not varLeaks then
                Just
                    (mkThm
                        (Dict.union baseThm.assumptions stepHyps)
                        (FForAll (Binder varName Typing.int) (FImplies nonNegHyp body))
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
                Just (build (Dict.union hypsT hypsF) tTrue.conclusion)

            else
                Nothing

        ( RIntAxiom ax, [] ) ->
            Just (mkThm Dict.empty (intAxiomFormula ax))

        _ ->
            Nothing


defined : Program -> Expr -> Bool
defined prog expr =
    Elm.isValue prog expr || Elm.isTotalExpr prog expr


type Descent
    = Direct String
    | Guarded


{-| Induct on finite constructor size. Only a field of the exact recursive
type gets an unconditional hypothesis. In a list or Maybe, the child is
strictly smaller only after a decomposition has been proved. Use raw CBV
evaluation to the field value as the guard, so membership never depends
on a partial equality test. Empty containers supply no such evidence.

Compare the original schemes, including all parameters and qualifications,
before instantiating them at the induction binder.

-}
inductionHypotheses : Program -> Binder -> Formula -> String -> List String -> List ( Descent, Formula )
inductionHypotheses prog binder body ctor vars =
    let
        avoid =
            Set.union (Set.fromList vars) (formulaFreeVars body)

        child =
            freshFormulaVar avoid "$child"

        before =
            freshFormulaVar avoid "$prefix"

        after =
            freshFormulaVar avoid "$suffix"

        list =
            Named "List" [ binder.sort ]

        predicate variable =
            substFormula binder.name (EVar variable) body

        guarded field extra decomposition =
            ( Guarded
            , List.foldr FForAll
                (FImplies (FEval decomposition (EVar field)) (predicate child))
                (Binder child binder.sort :: extra)
            )

        hypothesis parent field sort =
            if sort == parent then
                Just ( Direct field, predicate field )

            else if sort == Named "List" [ parent ] then
                Just
                    (guarded field
                        [ Binder before list, Binder after list ]
                        (EPrim PAppend [ EVar before, ECtor "::" [ EVar child, EVar after ] ])
                    )

            else if sort == Named "Maybe" [ parent ] then
                Just (guarded field [] (ECtor "Just" [ EVar child ]))

            else
                Nothing
    in
    case Typing.ctorScheme prog ctor of
        Just scheme ->
            List.map2 (hypothesis (Typing.result scheme)) vars (Typing.arguments scheme)
                |> List.filterMap identity

        Nothing ->
            []


checkStructuralInduction :
    Program
    -> Typing.Context
    -> String
    -> Binder
    -> Formula
    -> List ( String, List String )
    -> List Theorem
    -> Maybe Theorem
checkStructuralInduction prog context typeName varName body ctorVars branchThms =
    case Typing.inductionConstructors prog typeName of
        Nothing ->
            Nothing

        Just ctors ->
            checkBranches prog context varName body ctors ctorVars branchThms Dict.empty


checkBranches :
    Program
    -> Typing.Context
    -> Binder
    -> Formula
    -> List Elm.CtorDecl
    -> List ( String, List String )
    -> List Theorem
    -> Assumptions
    -> Maybe Theorem
checkBranches prog context varName body ctors ctorVars thms accHyps =
    case ( ctors, ctorVars, thms ) of
        ( [], [], [] ) ->
            Just (make prog context accHyps (All varName (tree body)))

        ( ctor :: restCtors, ( cName, vars ) :: restVars, (Theorem br) :: restThms ) ->
            let
                distinctVars =
                    Set.size (Set.fromList vars) == List.length vars

                patternExpr =
                    ECtor ctor.name (List.map EVar vars)

                expectedConcl =
                    substFormula varName.name patternExpr body

                ihFormulas =
                    inductionHypotheses prog varName body ctor.name vars |> List.map Tuple.second

                remainingHyps =
                    List.foldl removeFormula br.assumptions ihFormulas

                varSet =
                    Set.fromList vars

                leaks =
                    List.any (\h -> not (Set.isEmpty (Set.intersect varSet (formulaFreeVars h)))) (Dict.values remainingHyps)
                        || List.any (\v -> not (Elm.variable v) || (v /= varName.name && Set.member v (formulaFreeVars body))) vars
            in
            if
                cName
                    == ctor.name
                    && List.length vars
                    == ctor.arity
                    && distinctVars
                    && br.conclusion
                    == tree expectedConcl
                    && not leaks
            then
                checkBranches prog context varName body restCtors restVars restThms (Dict.union accHyps remainingHyps)

            else
                Nothing

        _ ->
            Nothing


{-| Symbolic arithmetic is over exact integers. The evaluator never
embeds a rounded host number into that model. In particular cancellation
cannot erase a blocked or out-of-range intermediate operation.
-}
checkedAxiom : Program -> IntAxiom -> Maybe Typing.Context
checkedAxiom prog ax =
    let
        operands =
            case ax of
                AxAddZeroRight x ->
                    [ x ]

                AxAddZeroLeft x ->
                    [ x ]

                AxAddComm x y ->
                    [ x, y ]

                AxAddAssoc x y z ->
                    [ x, y, z, EPrim PAdd [ x, y ], EPrim PAdd [ y, z ] ]

                AxSubSelf x ->
                    [ x ]

                AxSubAdd x y ->
                    [ x, y, EPrim PSub [ x, y ] ]

                AxAddSub x y ->
                    [ x, y, EPrim PAdd [ x, y ] ]

                AxLeRefl x ->
                    [ x ]

                AxLeTrans x y z ->
                    [ x, y, z ]

                AxLeAntisym x y ->
                    [ x, y ]

                AxLeAddMono x y c ->
                    [ x, y, c, EPrim PAdd [ x, c ], EPrim PAdd [ y, c ] ]

                AxLeAddCancel x y c ->
                    [ x, y, c, EPrim PAdd [ x, c ], EPrim PAdd [ y, c ] ]

                AxLtToLeSucc x y ->
                    [ x, y ]

                AxLeSuccToLt x y ->
                    [ x, y ]

                AxLtToLe x y ->
                    [ x, y ]

                AxNotLeToGt x y ->
                    [ x, y ]

                AxNotLtToLe x y ->
                    [ x, y ]

                AxGtToLt x y ->
                    [ x, y ]

                AxGeToLe x y ->
                    [ x, y ]

                AxEqBoolTrue x y ->
                    [ x, y ]

                AxEqBoolFalse x y ->
                    [ x, y ]

                AxEqBoolRefl x ->
                    [ x ]

                AxNotBool b ->
                    [ b ]

        sort =
            case ax of
                -- Order reversal, weakening and transitivity hold on all
                -- supported total orders. The comparison expressions in
                -- the formula enforce comparability. Successor, addition
                -- and cancellation still require the discrete Int sort.
                AxLeRefl _ ->
                    Generic "order"

                AxLeTrans _ _ _ ->
                    Generic "order"

                AxLeAntisym _ _ ->
                    Generic "order"

                AxLtToLe _ _ ->
                    Generic "order"

                AxNotLeToGt _ _ ->
                    Generic "order"

                AxNotLtToLe _ _ ->
                    Generic "order"

                AxGtToLt _ _ ->
                    Generic "order"

                AxGeToLe _ _ ->
                    Generic "order"

                AxEqBoolTrue _ _ ->
                    Generic "equality"

                AxEqBoolFalse _ _ ->
                    Generic "equality"

                AxEqBoolRefl _ ->
                    Generic "equality"

                AxNotBool _ ->
                    Typing.bool

                _ ->
                    Typing.int
    in
    if List.all (Elm.isTotalExpr prog) operands then
        Typing.judge prog [] (List.map (\x -> ( x, sort )) operands)
            |> Result.andThen (\ctx -> checkFormula prog [ ctx ] (intAxiomFormula ax))
            |> Result.toMaybe

    else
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


functionParams : Program -> Elm.FuncDecl -> Typing.Context
functionParams prog func =
    case Dict.get func.name prog.signatures of
        Just scheme ->
            List.map2 Tuple.pair func.params (Typing.arguments scheme) |> Dict.fromList

        Nothing ->
            Dict.fromList (List.map (\x -> ( x, Generic x )) func.params)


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
            if Elm.hasMutualCycle prog func || not (Elm.dependenciesTotal prog func) || not (Elm.isTotalExpr prog measureExpr) || Set.member funcName (Elm.freeVars measureExpr) || (Typing.check prog (functionParams prog func) measureExpr Typing.int |> Result.toMaybe) == Nothing then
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
                                bindAll prog (functionParams prog func) (func.params ++ extraVars) bodyFormula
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
                    matches expected thm =
                        closed expected thm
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
collectCallSites =
    scanSites Dict.empty


type alias Site =
    ( List String, List Formula, List Expr )


contractSites : Program -> String -> Int -> Elm.FuncDecl -> List Formula -> Maybe (List Site)
contractSites prog target arity caller conditions =
    scanSites prog.funcs target arity (Set.fromList caller.params) [] conditions caller.body


{-| Preserve lexical guards at the definition of a recursive local function.
Its captured variables are fixed by the closure. Its ordinary parameters
range over every invocation, including recursive ones. Lifted definitions
are visited at their let binding, never followed through recursive calls.
-}
closureBody : Dict String Elm.FuncDecl -> Expr -> Expr
closureBody funcs rhs =
    case unrollSpecApp rhs of
        ( EGlobal name, args ) ->
            if String.contains ".$let_" name then
                case Dict.get name funcs of
                    Just fn ->
                        let
                            captures =
                                List.map2 Tuple.pair fn.params args

                            body =
                                List.foldr ELam fn.body (List.drop (List.length args) fn.params)
                        in
                        Elm.substMany captures body

                    Nothing ->
                        rhs

            else
                rhs

        _ ->
            rhs


scanSites : Dict String Elm.FuncDecl -> String -> Int -> Set String -> List String -> List Formula -> Expr -> Maybe (List Site)
scanSites lifted target arity avoid extraVars conds expr =
    let
        go =
            scanSites lifted target arity avoid extraVars conds

        goAll xs =
            List.foldr (\e acc -> Maybe.map2 (++) (go e) acc) (Just []) xs

        guarded condition =
            scanSites lifted target arity avoid extraVars (conds ++ [ condition ])

        bind x more body =
            if Set.member x avoid then
                Nothing

            else
                scanSites lifted target arity (Set.insert x avoid) (extraVars ++ [ x ]) (conds ++ more) body

        shortCircuit left right expected =
            Maybe.map2 (++) (go left) (guarded (FEq left (EBool expected)) right)
    in
    case expr of
        EGlobal name ->
            if name == target then
                Nothing

            else
                Just []

        ECtor "::" _ ->
            let
                ( items, tail ) =
                    Elm.listSpine expr
            in
            if List.isEmpty items then
                Nothing

            else
                Maybe.map2 (++) (goAll items) (go tail)

        ECtor _ args ->
            goAll args

        ERecord fields ->
            goAll (List.map Tuple.second fields)

        EAccess r _ ->
            go r

        EUpdate r fields ->
            Maybe.map2 (++) (go r) (goAll (List.map Tuple.second fields))

        ELam x body ->
            bind x [] body

        ELet x _ rhs body ->
            Maybe.map2 (++) (go (closureBody lifted rhs)) (bind x [ FEq (EVar x) rhs ] body)

        EIf c t f ->
            Maybe.map3 (\a b d -> a ++ b ++ d)
                (go c)
                (guarded (FEq c (EBool True)) t)
                (guarded (FEq c (EBool False)) f)

        ECase scrut arms ->
            let
                arm ( pat, body ) ( previous, acc ) =
                    let
                        ( matched, vars, next ) =
                            patternToExpr avoid pat

                        facts =
                            List.reverse previous ++ (FEq scrut matched :: patternFacts pat matched)

                        site =
                            if Set.isEmpty (Set.intersect avoid (Elm.patternVars pat)) then
                                scanSites lifted target arity next (extraVars ++ vars) (conds ++ facts) body

                            else
                                Nothing
                    in
                    ( excluded scrut pat :: previous, Maybe.map2 (++) acc site )
            in
            Maybe.map2 (++) (go scrut) (Tuple.second (List.foldl arm ( [], Just [] ) arms))

        EPrim PAnd [ left, right ] ->
            shortCircuit left right True

        EPrim POr [ left, right ] ->
            shortCircuit left right False

        EPrim _ args ->
            goAll args

        EApp (ELam x body) arg ->
            Maybe.map2 (++) (go arg) (go (Elm.subst x arg body))

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollSpecApp expr

                immediate fn remaining =
                    case ( fn, remaining ) of
                        ( ELam x body, a :: rest ) ->
                            immediate (Elm.subst x a body) rest

                        _ ->
                            List.foldl (\arg f -> EApp f arg) fn remaining
            in
            case head of
                EGlobal name ->
                    if name /= target then
                        goAll args

                    else if arity > 0 && List.length args >= arity then
                        goAll args |> Maybe.map (\nested -> ( extraVars, conds, List.take arity args ) :: nested)

                    else
                        Nothing

                ELam _ _ ->
                    Maybe.map2 (++) (goAll args) (go (immediate head args))

                _ ->
                    Maybe.map2 (++) (go head) (goAll args)

        _ ->
            Just []


excluded : Expr -> Pattern -> Formula
excluded scrut pat =
    case pat of
        PBool b ->
            FEq scrut (EBool (not b))

        PAs inner _ ->
            excluded scrut inner

        _ ->
            FEq (ECase scrut [ ( pat, EBool True ), ( PWild, EBool False ) ]) (EBool False)


patternFacts : Pattern -> Expr -> List Formula
patternFacts pat matched =
    case ( pat, matched ) of
        ( PAs inner x, _ ) ->
            FEq (EVar x) matched :: patternFacts inner matched

        ( PRecord fields, _ ) ->
            List.map (\( field, x ) -> FEq (EVar x) (EAccess matched field)) fields

        ( PCtor _ pats, ECtor _ args ) ->
            List.concat (List.map2 patternFacts pats args)

        _ ->
            []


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
        PRecord fields ->
            let
                names =
                    List.map Tuple.second fields

                ( whole, wildcards, next ) =
                    patternToExpr (Set.union avoid (Set.fromList names)) PWild
            in
            ( whole, names ++ wildcards, next )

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
            case lookupAll idxs table |> Maybe.andThen (step prog rule) of
                Just thm ->
                    replayStepsLoop prog rest (Array.push thm table) (Just thm)

                Nothing ->
                    Nothing


{-| Pure boolean derivability predicate defined directly in terms of `replaySteps`:
True iff the primitive step list produces a closed `Theorem` matching `goal`.
-}
derives : Program -> Formula -> List ( Rule, List Int ) -> Bool
derives prog goal steps =
    case prove prog goal steps of
        Just _ ->
            True

        Nothing ->
            False


prove : Program -> Formula -> List ( Rule, List Int ) -> Maybe Theorem
prove prog goal steps =
    case replaySteps prog steps of
        Just thm ->
            if closed goal thm then
                Just thm

            else
                Nothing

        Nothing ->
            Nothing


lookupAll : List Int -> Array a -> Maybe (List a)
lookupAll idxs arr =
    List.foldr (\i acc -> Maybe.map2 (::) (Array.get i arr) acc) (Just []) idxs


formulaFreeVars : Formula -> Set String
formulaFreeVars formula =
    case formula of
        FTrue ->
            Set.empty

        FFalse ->
            Set.empty

        FEq a b ->
            Set.union (Elm.freeVars a) (Elm.freeVars b)

        FReach a b ->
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
            Set.remove x.name (formulaFreeVars p)

        FExists x p ->
            Set.remove x.name (formulaFreeVars p)


substFormula : String -> Expr -> Formula -> Formula
substFormula target rep formula =
    substFormulaEnv (Dict.singleton target rep) formula


substFormulaEnv : Dict String Expr -> Formula -> Formula
substFormulaEnv env formula =
    materialize True (substTree identity env (tree formula))


substTree : (Sort -> Sort) -> Dict String Expr -> Tree -> Tree
substTree specialize env t =
    let
        visit =
            substTree specialize env

        substE e =
            Elm.substMany (Dict.toList env) e

        under ctor original body =
            let
                x =
                    { original | sort = specialize original.sort }

                envWithout =
                    Dict.remove x.name env

                envFree =
                    Dict.values env |> List.foldl (\v acc -> Set.union (Elm.freeVars v) acc) Set.empty
            in
            if Set.member x.name envFree && not (Dict.isEmpty envWithout) then
                let
                    avoid =
                        Set.union envFree (formulaFreeVars (materialize False body)) |> Set.insert x.name

                    fresh =
                        freshFormulaVar avoid x.name
                in
                ctor { x | name = fresh } (substTree specialize (Dict.insert x.name (EVar fresh) envWithout) body)

            else
                ctor x (substTree specialize envWithout body)
    in
    case t of
        Twice p ->
            Twice (visit p)

        Both p q ->
            both (visit p) (visit q)

        Either p q ->
            Either (visit p) (visit q)

        Given p q ->
            Given (materialize True (visit (tree p))) (visit q)

        All x p ->
            under All x p

        Leaf (FEq a b) ->
            Leaf (FEq (substE a) (substE b))

        Leaf (FReach a b) ->
            Leaf (FReach (substE a) (substE b))

        Leaf (FEval a b) ->
            Leaf (FEval (substE a) (substE b))

        Leaf (FNot p) ->
            Leaf (FNot (materialize True (visit (tree p))))

        Leaf (FExists x p) ->
            under (\v q -> Leaf (FExists v (materialize True q))) x (tree p)

        _ ->
            t


freshFormulaVar : Set String -> String -> String
freshFormulaVar avoid base =
    if Set.member base avoid then
        freshFormulaVar avoid (base ++ "_")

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

        FReach a b ->
            Elm.exprToString a ++ " ↦* " ++ Elm.exprToString b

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
            "(∀" ++ x.name ++ " : " ++ Typing.describe x.sort ++ ". " ++ formulaToString p ++ ")"

        FExists x p ->
            "(∃" ++ x.name ++ " : " ++ Typing.describe x.sort ++ ". " ++ formulaToString p ++ ")"
