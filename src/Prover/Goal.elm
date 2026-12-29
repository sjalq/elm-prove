module Prover.Goal exposing (Branches, extractTopGoal, extractTopGoalIn, extractTopGoalWarm, lowerProp, proofBranches, proofCall, setLocals)

{-| Extract source goals and branch binders independently of proof search.
-}

import Dict
import Elm.Syntax.Expression as Syn exposing (Expression(..))
import Elm.Syntax.Node as Node exposing (Node(..))
import Prover.Elm as Elm exposing (Binder, CtorDecl, Expr(..), Pattern(..), Sort(..))
import Prover.Lower exposing (lowerArgPatterns, lowerExpr, lowerName, lowerPattern, parameterEnv, unwrapExpr)
import Prover.Resolve as Resolve exposing (LowerEnv)
import Prover.Spec as Spec exposing (Formula(..))
import Prover.Typing as Typing
import Set exposing (Set)


extractTopGoal : LowerEnv -> List String -> Expression -> Result String ( Formula, Formula )
extractTopGoal env params expr =
    extractProofFormula env expr
        |> Result.andThen
            (\inner ->
                Spec.bindAll env.program env.bindings params inner
                    |> Result.map (\( _, full ) -> ( inner, full ))
            )


extractTopGoalIn : Spec.Environment -> LowerEnv -> List String -> Expression -> Result String ( Formula, Formula )
extractTopGoalIn environment env params expr =
    extractTopGoalWarm environment env params expr |> Result.map (\( _, inner, full ) -> ( inner, full ))


extractTopGoalWarm : Spec.Environment -> LowerEnv -> List String -> Expression -> Result String ( Spec.Environment, Formula, Formula )
extractTopGoalWarm environment env params expr =
    extractProofFormula env expr
        |> Result.andThen
            (\inner ->
                Spec.bindAllWarm environment env.bindings params inner
                    |> Result.map (\( nextEnv, _, full ) -> ( nextEnv, inner, full ))
            )


extractProofFormula : LowerEnv -> Expression -> Result String Formula
extractProofFormula env rawExpr =
    let
        expr =
            unwrapExpr rawExpr

        branch node =
            extractProofFormula env (Node.value node)
    in
    case expr of
        CaseExpression cb ->
            extractCaseGoal env cb

        IfBlock condition yes no ->
            let
                test =
                    Tuple.first (lowerExpr env condition)
            in
            Result.map2 (\p q -> FAnd (FImplies (FEq test (EBool True)) p) (FImplies (FEq test (EBool False)) q))
                (branch yes)
                (branch no)

        -- fallback-ok: Non-branch expressions must resolve to a proof combinator.
        _ ->
            case proofCall env expr of
                Just ( "claim", [ prop, _ ] ) ->
                    lowerProp env prop

                Just ( "when", [ cond, inner ] ) ->
                    branch inner |> Result.map (FImplies (FEq (Tuple.first (lowerExpr env cond)) (EBool True)))

                Just ( "assume", [ prop, inner ] ) ->
                    Result.map2 FImplies (lowerProp env prop) (branch inner)

                Just ( "trivial", [] ) ->
                    Ok FTrue

                -- fallback-ok: Unknown combinators cannot declare a goal.
                _ ->
                    Err "Expected claim, when, assume, trivial, if or case"


type alias Arm =
    { ctor : CtorDecl
    , vars : List String
    , value : Expr
    , env : LowerEnv
    , proof : Expression
    }


type alias Branches =
    { scrut : Expr, sort : Sort, arms : List Arm }


{-| Compile a _single_ decision table shared by goal extraction and
elaboration. Only flat, disjoint constructor patterns plus an optional final
catch-all are supported in proofs. Every source arm must be consumed.
-}
proofBranches : LowerEnv -> Syn.CaseBlock -> Result String Branches
proofBranches env cb =
    let
        scrut =
            Tuple.first (lowerExpr env cb.expression)

        slot p =
            case p of
                PVar _ ->
                    True

                PWild ->
                    True

                -- fallback-ok: Nested patterns do not qualify as flat proof slots.
                _ ->
                    False

        makeArm sort ctor pats catchAll rhs =
            let
                field i p =
                    case p of
                        PVar x ->
                            x

                        -- fallback-ok: A wildcard needs a fresh internal field variable.
                        _ ->
                            "$field_" ++ Resolve.position rhs ++ "_" ++ String.fromInt i

                names =
                    List.indexedMap field pats

                value =
                    case ctor.name of
                        "True" ->
                            EBool True

                        "False" ->
                            EBool False

                        -- fallback-ok: Non-Boolean branches use their declared constructor.
                        _ ->
                            ECtor ctor.name (List.map EVar names)

                bound =
                    case catchAll of
                        Nothing ->
                            env.substitutions

                        Just x ->
                            Dict.insert x value env.substitutions

                replacements =
                    case scrut of
                        EVar x ->
                            Dict.insert x value bound

                        -- fallback-ok: Only a variable scrutinee adds a direct substitution.
                        _ ->
                            bound
            in
            if not (List.all slot pats) || List.length names /= ctor.arity then
                Err "Nested or malformed constructor patterns in proof cases are unsupported"

            else if List.length names /= Set.size (Set.fromList names) || List.any (\x -> Set.member x env.locals) names then
                Err "Duplicate or shadowing case binding"

            else
                Typing.judge env.program [ env.bindings ] [ ( value, sort ) ]
                    |> Result.map
                        (\bindings ->
                            Arm ctor
                                names
                                value
                                { env | locals = Set.union env.locals (Set.fromList names), substitutions = replacements, bindings = bindings }
                                (Node.value rhs)
                        )

        build sort decl =
            let
                choose ( Node _ raw, rhs ) ( remaining, acc ) =
                    let
                        explicit name pats =
                            case Dict.get name remaining of
                                Just ctor ->
                                    makeArm sort ctor pats Nothing rhs
                                        |> Result.map (\arm -> ( Dict.remove name remaining, Dict.insert name arm acc ))

                                Nothing ->
                                    Err ("Unknown or redundant proof case " ++ name)

                        fallback binding =
                            let
                                add name ctor built =
                                    Result.map2 (Dict.insert name)
                                        (makeArm sort ctor (List.repeat ctor.arity PWild) binding rhs)
                                        built
                            in
                            if Dict.isEmpty remaining then
                                Err "Redundant proof case or misplaced catch-all"

                            else
                                Dict.foldl add (Ok acc) remaining |> Result.map (Tuple.pair Dict.empty)
                    in
                    case lowerPattern env raw of
                        PBool True ->
                            explicit "True" []

                        PBool False ->
                            explicit "False" []

                        PCtor name pats ->
                            explicit name pats

                        PWild ->
                            fallback Nothing

                        PVar x ->
                            fallback (Just x)

                        -- fallback-ok: Reject patterns outside the proof case fragment.
                        _ ->
                            Err "Unsupported proof pattern"

                finish ( _, arms ) =
                    let
                        ordered ctor rest =
                            Result.map2 (::)
                                (Dict.get ctor.name arms |> Result.fromMaybe ("Missing proof case " ++ ctor.name))
                                rest
                    in
                    List.foldr ordered (Ok []) decl.ctors |> Result.map (Branches scrut sort)

                constructors =
                    Dict.fromList (List.map (\ctor -> ( ctor.name, ctor )) decl.ctors)
            in
            List.foldl (\arm -> Result.andThen (choose arm)) (Ok ( constructors, Dict.empty )) cb.cases
                |> Result.andThen finish
    in
    Typing.infer env.program env.bindings scrut
        |> Result.andThen
            (\sort ->
                Dict.get (Typing.typeName sort) env.program.types
                    |> Result.fromMaybe ("Unknown proof case type " ++ Typing.describe sort)
                    |> Result.andThen (build sort)
            )


extractCaseGoal : LowerEnv -> Syn.CaseBlock -> Result String Formula
extractCaseGoal env cb =
    let
        extract arm rest =
            Result.map2 (\g tail -> ( arm.value, g ) :: tail) (extractProofFormula arm.env arm.proof) rest

        validate scrut branches =
            case branches of
                [] ->
                    Err "Empty case expression in proof"

                ( value, first ) :: rest ->
                    let
                        general =
                            case scrut of
                                EVar v ->
                                    antiUnifyBranchGoals v value first rest

                                -- fallback-ok: A computed scrutinee cannot introduce a generalization variable.
                                _ ->
                                    first

                        matches ( actual, written ) =
                            case scrut of
                                EVar v ->
                                    Spec.substFormula v actual general == written

                                -- fallback-ok: A computed scrutinee requires the exact common goal.
                                _ ->
                                    written == general
                    in
                    if List.all matches branches then
                        Ok general

                    else
                        Err "A written case claim or assumption differs from the specialization of the inferred goal"
    in
    proofBranches env cb
        |> Result.andThen
            (\branches ->
                List.foldr extract (Ok []) branches.arms |> Result.andThen (validate branches.scrut)
            )


antiUnifyBranchGoals : String -> Expr -> Formula -> List ( Expr, Formula ) -> Formula
antiUnifyBranchGoals varName pat1 g1 rest =
    case rest of
        [] ->
            abstractExprInFormula varName pat1 g1

        ( pat2, g2 ) :: _ ->
            antiUnifyFormula varName pat1 pat2 g1 g2


antiUnifyFormula : String -> Expr -> Expr -> Formula -> Formula -> Formula
antiUnifyFormula v p1 p2 f1 f2 =
    case ( f1, f2 ) of
        ( FEq a1 b1, FEq a2 b2 ) ->
            FEq (antiUnifyExpr v p1 p2 a1 a2) (antiUnifyExpr v p1 p2 b1 b2)

        ( FEval a1 b1, FEval a2 b2 ) ->
            FEval (antiUnifyExpr v p1 p2 a1 a2) (antiUnifyExpr v p1 p2 b1 b2)

        ( FNot x1, FNot x2 ) ->
            FNot (antiUnifyFormula v p1 p2 x1 x2)

        ( FAnd a1 b1, FAnd a2 b2 ) ->
            FAnd (antiUnifyFormula v p1 p2 a1 a2) (antiUnifyFormula v p1 p2 b1 b2)

        ( FOr a1 b1, FOr a2 b2 ) ->
            FOr (antiUnifyFormula v p1 p2 a1 a2) (antiUnifyFormula v p1 p2 b1 b2)

        ( FImplies a1 b1, FImplies a2 b2 ) ->
            FImplies (antiUnifyFormula v p1 p2 a1 a2) (antiUnifyFormula v p1 p2 b1 b2)

        ( FForAll x1 b1, FForAll x2 b2 ) ->
            if x1 == x2 then
                FForAll x1 (antiUnifyFormula v p1 p2 b1 b2)

            else
                f1

        ( FExists x1 b1, FExists x2 b2 ) ->
            if x1 == x2 then
                FExists x1 (antiUnifyFormula v p1 p2 b1 b2)

            else
                f1

        -- fallback-ok: Disparate branch shapes still need subsequent exact validation.
        _ ->
            f1


antiUnifyExpr : String -> Expr -> Expr -> Expr -> Expr -> Expr
antiUnifyExpr v p1 p2 e1 e2 =
    if e1 == p1 && e2 == p2 then
        EVar v

    else if e1 == EVar v && e2 == EVar v then
        EVar v

    else
        case ( e1, e2 ) of
            ( ECtor c1 as1, ECtor c2 as2 ) ->
                if c1 == c2 && List.length as1 == List.length as2 then
                    ECtor c1 (List.map2 (antiUnifyExpr v p1 p2) as1 as2)

                else
                    EVar v

            ( EApp f1 a1, EApp f2 a2 ) ->
                EApp (antiUnifyExpr v p1 p2 f1 f2) (antiUnifyExpr v p1 p2 a1 a2)

            ( EPrim op1 as1, EPrim op2 as2 ) ->
                if op1 == op2 && List.length as1 == List.length as2 then
                    EPrim op1 (List.map2 (antiUnifyExpr v p1 p2) as1 as2)

                else
                    EVar v

            ( EIf c1 t1 f1_, EIf c2 t2 f2_ ) ->
                EIf (antiUnifyExpr v p1 p2 c1 c2) (antiUnifyExpr v p1 p2 t1 t2) (antiUnifyExpr v p1 p2 f1_ f2_)

            ( EAccess r1 fld1, EAccess r2 fld2 ) ->
                if fld1 == fld2 then
                    EAccess (antiUnifyExpr v p1 p2 r1 r2) fld1

                else
                    EVar v

            ( ERecord fs1, ERecord fs2 ) ->
                if List.length fs1 == List.length fs2 && List.map Tuple.first fs1 == List.map Tuple.first fs2 then
                    ERecord (List.map2 (\( k1, v1 ) ( _, v2 ) -> ( k1, antiUnifyExpr v p1 p2 v1 v2 )) fs1 fs2)

                else
                    EVar v

            ( EUpdate r1 fs1, EUpdate r2 fs2 ) ->
                if List.length fs1 == List.length fs2 && List.map Tuple.first fs1 == List.map Tuple.first fs2 then
                    EUpdate (antiUnifyExpr v p1 p2 r1 r2) (List.map2 (\( k1, v1 ) ( _, v2 ) -> ( k1, antiUnifyExpr v p1 p2 v1 v2 )) fs1 fs2)

                else
                    EVar v

            ( ELet x1 s1 r1 b1, ELet x2 s2 r2 b2 ) ->
                if x1 == x2 && s1 == s2 then
                    ELet x1 s1 (antiUnifyExpr v p1 p2 r1 r2) (antiUnifyExpr v p1 p2 b1 b2)

                else
                    EVar v

            ( ELam x1 b1, ELam x2 b2 ) ->
                if x1 == x2 then
                    ELam x1 (antiUnifyExpr v p1 p2 b1 b2)

                else
                    EVar v

            ( ECase s1 a1, ECase s2 a2 ) ->
                if List.length a1 == List.length a2 && List.map Tuple.first a1 == List.map Tuple.first a2 then
                    ECase (antiUnifyExpr v p1 p2 s1 s2) (List.map2 (\( pat, b1 ) ( _, b2 ) -> ( pat, antiUnifyExpr v p1 p2 b1 b2 )) a1 a2)

                else
                    EVar v

            -- fallback-ok: Only identical terms or valid abstractions may be shared.
            _ ->
                if e1 == e2 then
                    e1

                else
                    EVar v


abstractExprInFormula : String -> Expr -> Formula -> Formula
abstractExprInFormula v patExpr formula =
    let
        patVars =
            Set.insert v (Elm.freeVars patExpr)

        repExpr e =
            if e == patExpr then
                EVar v

            else
                case e of
                    ECtor c args ->
                        ECtor c (List.map repExpr args)

                    EApp f a ->
                        EApp (repExpr f) (repExpr a)

                    EPrim op args ->
                        EPrim op (List.map repExpr args)

                    EIf c t f ->
                        EIf (repExpr c) (repExpr t) (repExpr f)

                    EAccess r fld ->
                        EAccess (repExpr r) fld

                    ERecord fs ->
                        ERecord (List.map (\( k, val ) -> ( k, repExpr val )) fs)

                    EUpdate r fs ->
                        EUpdate (repExpr r) (List.map (\( k, val ) -> ( k, repExpr val )) fs)

                    ELet x sig rhs body ->
                        ELet x sig (repExpr rhs) (if Set.member x patVars then body else repExpr body)

                    ELam x body ->
                        if Set.member x patVars then
                            e

                        else
                            ELam x (repExpr body)

                    ECase scrut arms ->
                        ECase (repExpr scrut)
                            (List.map
                                (\( pat, body ) ->
                                    ( pat
                                    , if Set.isEmpty (Set.intersect (Elm.patternVars pat) patVars) then
                                        repExpr body

                                      else
                                        body
                                    )
                                )
                                arms
                            )

                    -- fallback-ok: Leaves without the target expression remain unchanged.
                    _ ->
                        e
    in
    case formula of
        FTrue ->
            FTrue

        FFalse ->
            FFalse

        FEq a b ->
            FEq (repExpr a) (repExpr b)

        FReach _ _ ->
            formula

        FEval a b ->
            FEval (repExpr a) (repExpr b)

        FNot p ->
            FNot (abstractExprInFormula v patExpr p)

        FAnd p q ->
            FAnd (abstractExprInFormula v patExpr p) (abstractExprInFormula v patExpr q)

        FOr p q ->
            FOr (abstractExprInFormula v patExpr p) (abstractExprInFormula v patExpr q)

        FImplies p q ->
            FImplies (abstractExprInFormula v patExpr p) (abstractExprInFormula v patExpr q)

        FForAll x p ->
            if x.name == v then
                formula

            else
                FForAll x (abstractExprInFormula v patExpr p)

        FExists x p ->
            if x.name == v then
                formula

            else
                FExists x (abstractExprInFormula v patExpr p)


lowerProp : LowerEnv -> Node Expression -> Result String Formula
lowerProp env (Node _ raw) =
    let
        term node =
            Tuple.first (lowerExpr env node)

        quantifier ctor node =
            case unwrapExpr (Node.value node) of
                LambdaExpression lam ->
                    lowerQuantifier env ctor lam

                -- fallback-ok: A quantifier must be written with a lambda.
                _ ->
                    Err "Quantifiers expect a lambda expression"
    in
    case proofCall env raw of
        Just ( "equal", [ a, b ] ) ->
            Ok (FEq (term a) (term b))

        Just ( "evaluates", [ a, b ] ) ->
            Ok (FEval (term a) (term b))

        Just ( "true", [] ) ->
            Ok FTrue

        Just ( "false", [] ) ->
            Ok FFalse

        Just ( "not", [ p ] ) ->
            Result.map FNot (lowerProp env p)

        Just ( "and", [ p, q ] ) ->
            Result.map2 FAnd (lowerProp env p) (lowerProp env q)

        Just ( "or", [ p, q ] ) ->
            Result.map2 FOr (lowerProp env p) (lowerProp env q)

        Just ( "implies", [ p, q ] ) ->
            Result.map2 FImplies (lowerProp env p) (lowerProp env q)

        Just ( "forAll", [ lam ] ) ->
            quantifier FForAll lam

        Just ( "exists", [ lam ] ) ->
            quantifier FExists lam

        -- fallback-ok: Reject every unrecognized proposition combinator.
        _ ->
            Err "Expected a Proof.Prop combinator (equal, evaluates, true, false, not, and, or, implies, forAll, exists)"


lowerQuantifier : LowerEnv -> (Binder -> Formula -> Formula) -> Syn.Lambda -> Result String Formula
lowerQuantifier env ctor lam =
    let
        ( names, wrappers, locals ) =
            lowerArgPatterns env lam.args env.locals

        term =
            Tuple.first (lowerExpr (setLocals locals env) lam.expression)
                |> (\body -> List.foldr (\wrap -> wrap) body wrappers)
                |> (\body -> List.foldr ELam body names)
    in
    case names of
        [ name ] ->
            if Set.member name env.locals then
                Err "Quantifiers require a fresh binding"

            else
                Typing.infer env.program env.bindings term
                    |> Result.andThen
                        (\scheme ->
                            case Typing.arguments scheme of
                                [ sort ] ->
                                    lowerProp (parameterEnv { env | bindings = Dict.insert name sort env.bindings } names lam.args) lam.expression
                                        |> Result.map (ctor (Binder name sort))

                                -- fallback-ok: Unsupported bodies cannot form a quantified goal.
                                _ ->
                                    Err "Invalid quantifier body"
                        )

        -- fallback-ok: Quantifiers bind exactly one parameter.
        _ ->
            Err "Quantifiers require exactly one parameter"


{-| Peel ordinary Elm application syntax once. Resolve the head in the
lexical scope before assigning any special meaning to a combinator.
-}
proofCall : LowerEnv -> Expression -> Maybe ( String, List (Node Expression) )
proofCall env raw =
    let
        collect expr args =
            case unwrapExpr expr of
                Application (head :: rest) ->
                    collect (Node.value head) (rest ++ args)

                OperatorApplication "<|" _ f arg ->
                    collect (Node.value f) (arg :: args)

                OperatorApplication "|>" _ arg f ->
                    collect (Node.value f) (arg :: args)

                FunctionOrValue modParts name ->
                    if lowerName env modParts name == EGlobal ("Proof." ++ name) then
                        Just ( name, args )

                    else
                        Nothing

                -- fallback-ok: A computed head has no special proof meaning.
                _ ->
                    Nothing
    in
    collect raw []


setLocals : Set String -> LowerEnv -> LowerEnv
setLocals locs env =
    { env | locals = locs }
