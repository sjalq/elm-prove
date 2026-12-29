module Prover.Obligations exposing (classify, invalidDeclarations, processMeasures, processRequires)

{-| Partition source declarations exactly once. Termination obligations
precede theorems and call-site contracts use only verified lemmas.
-}

import Dict exposing (Dict)
import Elm.Syntax.Declaration exposing (Declaration(..))
import Elm.Syntax.Expression exposing (Expression(..))
import Elm.Syntax.Node as Node exposing (Node(..))
import Prover.Build exposing (emptyCtx, runGoalProof, unrollApp)
import Prover.Elm as Elm exposing (Expr(..), Program)
import Prover.Goal exposing (proofCall, setLocals)
import Prover.Lower exposing (Closures, RawProofDecl, localClosure, lowerExpr)
import Prover.Resolve as Resolve exposing (LowerEnv, ParsedModule)
import Prover.Search exposing (proveFormulaAuto)
import Prover.Spec as Spec exposing (Formula(..))
import Prover.Typing as Typing
import Prover.Verification exposing (ClosedProof, Kind(..), Mode(..), ProofResult(..), details, failResult, registration, verifyObligation)
import Set


type alias Target =
    { modName : String
    , declName : String
    , targetFunc : String
    , paramNames : List String
    , predicate : Expr
    }


type alias Inventory =
    { theorems : List RawProofDecl
    , measures : List (Result ProofResult Target)
    , contracts : List (Result ProofResult Target)
    }


classify : Program -> List RawProofDecl -> Inventory
classify prog decls =
    let
        add decl inventory =
            let
                env =
                    setLocals (Set.fromList decl.paramNames) decl.env

                body =
                    Node.value (Node.value decl.func.declaration).expression

                target =
                    extractTarget prog decl env
            in
            case proofCall env body of
                Just ( "terminatesBy", args ) ->
                    { inventory | measures = target Measure args :: inventory.measures }

                Just ( "requires", args ) ->
                    { inventory | contracts = target Contract args :: inventory.contracts }

                -- fallback-ok: Other declarations must pass theorem extraction.
                _ ->
                    { inventory | theorems = decl :: inventory.theorems }
    in
    List.foldr add (Inventory [] [] []) decls


{-| Source errors stop certification. Still associate malformed contracts
and measures with their declarations, including unresolved target modules.
-}
invalidDeclarations : List String -> List ParsedModule -> List ProofResult
invalidDeclarations errors modules =
    let
        index =
            Resolve.indexModules modules

        scan m =
            let
                env =
                    Resolve.environment m.name m.file.imports index

                diagnose (Node _ decl) =
                    case decl of
                        FunctionDeclaration fn ->
                            let
                                impl =
                                    Node.value fn.declaration

                                name =
                                    Node.value impl.name

                                prefix =
                                    m.name ++ "." ++ name ++ ":"

                                body =
                                    Node.value impl.expression

                                fail msg kind =
                                    Just (failResult m.name name kind "" msg)

                                failure error =
                                    case proofCall env body of
                                        Just ( "requires", _ ) ->
                                            fail error Contract

                                        Just ( "terminatesBy", _ ) ->
                                            fail error Measure

                                        -- fallback-ok: Only contracts and measures need a source-error row here.
                                        _ ->
                                            Nothing
                            in
                            List.filter (String.startsWith prefix) errors |> List.head |> Maybe.andThen failure

                        -- fallback-ok: Only functions can declare obligations.
                        _ ->
                            Nothing
            in
            List.filterMap diagnose m.file.declarations
    in
    List.concatMap scan modules


{-| A declaration describes the entire domain of its target. Substituting
a permutation is valid, dropping arguments or identifying two is not.
-}
extractTarget : Program -> RawProofDecl -> LowerEnv -> Kind -> List (Node Expression) -> Result ProofResult Target
extractTarget prog decl env kind arguments =
    let
        name =
            Node.value (Node.value decl.func.declaration).name

        combinator =
            if kind == Measure then
                "terminatesBy"

            else
                "requires"

        fail error =
            Err (failResult decl.modName name kind "" (combinator ++ ": " ++ error))

        extract callNode predicateNode =
            let
                ( call, _ ) =
                    lowerExpr env callNode

                ( predicate, _ ) =
                    lowerExpr env predicateNode

                ( head, args ) =
                    unrollApp call

                local arg =
                    case arg of
                        EVar x ->
                            Just x

                        -- fallback-ok: A non-variable argument fails the parameter permutation check.
                        _ ->
                            Nothing

                names =
                    List.filterMap local args
            in
            case head of
                EGlobal target ->
                    case Dict.get target prog.funcs of
                        Nothing ->
                            fail ("Unknown function " ++ target)

                        Just func ->
                            if List.isEmpty args || List.length func.params /= List.length args || List.length names /= List.length args || List.sort names /= List.sort decl.paramNames || Set.size (Set.fromList names) /= List.length names then
                                fail "Expected a saturated call using each declaration parameter exactly once"

                            else
                                let
                                    body =
                                        Elm.substMany (List.map2 (\x y -> ( x, EVar y )) names func.params) predicate

                                    expected =
                                        if kind == Measure then
                                            Typing.int

                                        else
                                            Typing.bool

                                    parameters =
                                        Spec.functionParams prog func
                                in
                                case Typing.check prog parameters body expected of
                                    Err msg ->
                                        fail msg

                                    Ok _ ->
                                        Ok
                                            { modName = decl.modName
                                            , declName = name
                                            , targetFunc = target
                                            , paramNames = func.params
                                            , predicate = body
                                            }

                -- fallback-ok: The target must be a direct named function.
                _ ->
                    fail "Expected a direct call to an app function"
    in
    case arguments of
        [ a, b ] ->
            if kind == Contract then
                extract b a

            else
                extract a b

        -- fallback-ok: Incorrect arity is a failed declaration.
        _ ->
            fail "Expected exactly two arguments"


processMeasures : Mode -> Spec.Environment -> List (Result ProofResult Target) -> ( Spec.Environment, List ProofResult )
processMeasures mode initial targets =
    let
        pass prog pending reversed =
            let
                attempt target ( current, deferred, acc ) =
                    case target of
                        Err failure ->
                            ( current, deferred, failure :: acc )

                        Ok spec ->
                            case verifyMeasure mode current spec of
                                Ok ( admitted, rows ) ->
                                    ( admitted, deferred, List.foldl (::) acc rows )

                                Err failure ->
                                    ( current, ( target, failure ) :: deferred, acc )

                ( next, retry, out ) =
                    List.foldl attempt ( prog, [], reversed ) pending
            in
            if List.isEmpty retry || List.length retry == List.length pending then
                ( next, List.reverse out ++ List.reverse (List.map Tuple.second retry) )

            else
                pass next (List.reverse (List.map Tuple.first retry)) out
    in
    pass initial targets []


verifyMeasure : Mode -> Spec.Environment -> Target -> Result ProofResult ( Spec.Environment, List ProofResult )
verifyMeasure mode prog spec =
    let
        description =
            spec.targetFunc ++ " terminatesBy " ++ Elm.exprToString spec.predicate

        fail msg =
            failResult spec.modName spec.declName Measure description msg

        ctx =
            emptyCtx prog

        prove count i goal =
            let
                name =
                    if count == 1 then
                        spec.declName

                    else
                        spec.declName ++ "#" ++ String.fromInt (i + 1)
            in
            verifyObligation mode
                prog
                spec.modName
                name
                Measure
                goal
                (\() -> runGoalProof prog goal (proveFormulaAuto 2 ctx goal))
                |> Result.mapError (\msg -> fail ("Failed termination obligation " ++ Spec.formulaToString goal ++ " (" ++ msg ++ ")"))

        collect item acc =
            Result.map2 (::) item acc
    in
    case Spec.measureObligationsIn prog spec.targetFunc spec.predicate of
        Nothing ->
            Err (fail "Cannot certify termination. Check all dependencies, the measure, and recursive call sites.")

        Just goals ->
            List.indexedMap (prove (List.length goals)) goals
                |> List.foldr collect (Ok [])
                |> Result.andThen
                    (\evidence ->
                        case Spec.admitMeasured prog spec.targetFunc spec.predicate (List.map (details >> .theorem) evidence) of
                            Nothing ->
                                Err (fail "Spec.admitMeasured rejected measure theorems")

                            Just next ->
                                if List.isEmpty evidence then
                                    Ok ( next, [ registration spec.modName spec.declName description ] )

                                else
                                    Ok ( next, List.map Verified evidence )
                    )


processRequires : Mode -> Spec.Environment -> Closures -> Dict String ClosedProof -> List (Result ProofResult Target) -> List ProofResult
processRequires mode prog closures lemmas specs =
    let
        add item conditions =
            case item of
                Err _ ->
                    conditions

                Ok spec ->
                    Dict.update spec.targetFunc
                        -- fallback-ok: The first contract starts an empty list of prior conditions.
                        (\old -> Just (FEq spec.predicate (EBool True) :: Maybe.withDefault [] old))
                        conditions

        byTarget =
            List.foldr add Dict.empty specs

        verify item =
            case item of
                Err failure ->
                    [ failure ]

                Ok spec ->
                    checkRequiresSpec mode prog closures lemmas byTarget spec
    in
    List.concatMap verify specs


checkRequiresSpec : Mode -> Spec.Environment -> Closures -> Dict String ClosedProof -> Dict String (List Formula) -> Target -> List ProofResult
checkRequiresSpec mode environment closures lemmas contracts spec =
    let
        prog =
            Spec.program environment

        callers =
            Dict.values prog.funcs
                |> List.filter (\fn -> not (Dict.member fn.name Elm.preludeProgram.funcs || Dict.member fn.name closures))

        sites limit caller =
            let
                preconditions =
                    -- fallback-ok: An unguarded caller may assume no preconditions.
                    Dict.get caller.name contracts |> Maybe.withDefault []

                types =
                    Spec.functionParams prog caller

                at ( extras, guards, args ) =
                    let
                        predicate =
                            Elm.substMany (List.map2 Tuple.pair spec.paramNames args) spec.predicate

                        body =
                            List.foldr FImplies (FEq predicate (EBool True)) guards

                        params =
                            caller.params ++ extras
                    in
                    Spec.bindAllIn environment types params body
                        |> Result.mapError (\reason -> ( caller.name, reason ))
                        |> Result.map (\( context, goal ) -> ( caller.name, context, goal ))
            in
            case Spec.contractSites (localClosure closures) limit spec.targetFunc (List.length spec.paramNames) caller preconditions of
                Err reason ->
                    [ Err ( caller.name, reason ) ]

                Ok calls ->
                    List.map at calls

        current =
            List.concatMap (sites Nothing) callers

        -- A longer inventory must account for every source-derived site
        -- in order, including the original strict argument obligations.
        covers pending expanded =
            case ( pending, expanded ) of
                ( [], _ ) ->
                    True

                ( _, [] ) ->
                    False

                ( first :: more, item :: rest ) ->
                    if item == first then
                        covers more rest

                    else
                        covers pending rest

        inventory =
            case mode of
                Generate ->
                    current

                Replay entries ->
                    let
                        prefix =
                            spec.modName ++ "." ++ spec.declName ++ " @ "

                        count =
                            Dict.keys entries |> List.filter (String.startsWith prefix) |> List.length
                    in
                    if count > List.length current then
                        let
                            legacy =
                                List.concatMap (sites (Just count)) callers
                        in
                        if List.length legacy == count && covers current legacy then
                            legacy

                        else
                            current

                    else
                        current

        check i site =
            let
                label caller =
                    spec.declName ++ " @ " ++ caller ++ "#" ++ String.fromInt (i + 1)

                fail caller goal error =
                    failResult spec.modName
                        (label caller)
                        Contract
                        goal
                        ("Caller " ++ caller ++ " may violate requires precondition of " ++ spec.targetFunc ++ ": " ++ error)
            in
            case site of
                Err ( caller, reason ) ->
                    fail caller "" reason

                Ok ( caller, types, goal ) ->
                    let
                        initial =
                            emptyCtx environment

                        ctx =
                            { initial | lemmas = lemmas, paramTypes = types }
                    in
                    case
                        verifyObligation mode
                            environment
                            spec.modName
                            (label caller)
                            Contract
                            goal
                            (\() -> runGoalProof environment goal (proveFormulaAuto 2 ctx goal))
                    of
                        Ok evidence ->
                            Verified evidence

                        Err error ->
                            fail caller (Spec.formulaToString goal) error
    in
    case inventory of
        [] ->
            [ registration spec.modName spec.declName (spec.targetFunc ++ " requires " ++ Elm.exprToString spec.predicate) ]

        obligations ->
            List.indexedMap check obligations
