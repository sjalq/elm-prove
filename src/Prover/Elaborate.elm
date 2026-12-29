module Prover.Elaborate exposing (buildTopTheorem)

{-| Interpret explicit Proof combinators against the extracted goal.
-}

import Array
import Dict
import Elm.Syntax.Expression exposing (Expression(..))
import Elm.Syntax.Node as Node exposing (Node(..))
import Prover.Arithmetic exposing (emitOmega)
import Prover.Build exposing (Builder, ProofCtx, RecursiveCall(..), emitChecked, emitEvalChain, extend, findHyp, firstJust, foldResult, freshIdent, reduceToNormal, resultOrElse, runGoalProof, spliceLemma, unrollApp)
import Prover.Check as Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Binder, Expr(..), PrimOp(..), Sort(..))
import Prover.Goal exposing (Branches, lowerProp, proofBranches, proofCall)
import Prover.Lower exposing (lowerExpr, unwrapExpr)
import Prover.Resolve exposing (LowerEnv)
import Prover.Rewrite exposing (Source(..), emitComputeEq, rewriteAll)
import Prover.Search exposing (convert, emitContradiction, proveByCompute, proveByStructuralInduct, proveFormulaAuto)
import Prover.Spec as Spec exposing (Formula(..))
import Prover.Typing as Typing
import Prover.Verification exposing (Draft, ProofError(..))
import Set


buildTopTheorem : ProofCtx -> LowerEnv -> List String -> Formula -> Formula -> Expression -> Result ProofError Draft
buildTopTheorem ctx env params innerGoal fullGoal bodyExpr =
    runGoalProof ctx.prog
        fullGoal
        (\b ->
            elaborateProofExpr ctx env innerGoal bodyExpr b
                |> Result.andThen (\( i, next ) -> wrapForAlls ctx.paramTypes params i next)
        )


elaborateBoolCase : ProofCtx -> Formula -> Branches -> Builder -> Result ProofError ( Int, Builder )
elaborateBoolCase ctx goal branches b =
    let
        prove arm acc =
            let
                test =
                    FEq branches.scrut arm.value
            in
            emitChecked (NAssume test) acc
                |> Result.andThen
                    (\( i, next ) ->
                        let
                            local =
                                { ctx | hyps = ( test, i ) :: ctx.hyps }
                        in
                        case branches.scrut of
                            EVar x ->
                                elaborateProofExpr local arm.env (Spec.substFormula x arm.value goal) arm.proof next
                                    |> Result.andThen (\( j, out ) -> substVarBack x arm.value goal i j out)

                            _ ->
                                elaborateProofExpr local arm.env goal arm.proof next
                    )
    in
    case branches.arms of
        [ yes, no ] ->
            prove yes b
                |> Result.andThen
                    (\( i, next ) ->
                        prove no next |> Result.andThen (\( j, out ) -> emitChecked (NBoolCases branches.scrut i j) out)
                    )

        _ ->
            Err (Failure "Incomplete Bool case")


substVarBack : String -> Expr -> Formula -> Int -> Int -> Builder -> Result ProofError ( Int, Builder )
substVarBack varName valExpr bodyGoal eqVarValIdx provedSubGoalIdx b0 =
    -- Given eqVarValIdx : EVar varName == valExpr and provedSubGoalIdx : bodyGoal[varName := valExpr],
    -- emit NSym eqVarValIdx : valExpr == EVar varName, then NSubst varName bodyGoal to get bodyGoal!
    if Spec.substFormula varName valExpr bodyGoal == bodyGoal then
        Ok ( provedSubGoalIdx, b0 )

    else
        emitChecked (NSym eqVarValIdx) b0
            |> Result.andThen
                (\( symIdx, b1 ) ->
                    emitChecked (NSubst varName bodyGoal symIdx provedSubGoalIdx) b1
                )


{-| Move dependent hypotheses inside the induction predicate. The IH of
each recursive field then has its own argument vector and proof index.
Specializing back at the scrutinee discharges the original hypotheses.
-}
elaborateAdtCase : ProofCtx -> Formula -> Branches -> Builder -> Result ProofError ( Int, Builder )
elaborateAdtCase ctx goal branches initial =
    let
        variable =
            case branches.scrut of
                EVar x ->
                    x

                _ ->
                    freshIdent (Set.union (Elm.freeVars branches.scrut) (Spec.formulaFreeVars goal)) "$scrut"

        ( dependent, independent ) =
            List.partition (\( h, _ ) -> Set.member variable (Spec.formulaFreeVars h)) ctx.hyps

        conditions =
            case branches.scrut of
                EVar _ ->
                    List.map Tuple.first dependent

                _ ->
                    [ FEq branches.scrut (EVar variable) ]

        body =
            List.foldr FImplies goal conditions

        isParameter =
            -- scale-ok: The theorem's parameter list is fixed across all induction branches.
            List.member variable ctx.selfParams

        specialize arm call =
            case call of
                At args i ->
                    At (List.map (Elm.subst variable arm.value) args) i

                InContainer parent h ->
                    InContainer parent (Spec.substFormula variable arm.value h)

        assumeIH ( descent, h ) res =
            let
                call i =
                    case descent of
                        Spec.Direct child ->
                            At (List.map (EVar >> Elm.subst variable (EVar child)) ctx.selfParams) i

                        Spec.Guarded ->
                            InContainer variable h
            in
            res
                |> Result.andThen
                    (\( local, b ) ->
                        emitChecked (NAssume h) b
                            |> Result.map
                                (\( i, next ) ->
                                    ( { local
                                        | hyps = ( h, i ) :: local.hyps
                                        , recursive =
                                            if isParameter then
                                                call i :: local.recursive

                                            else
                                                local.recursive
                                      }
                                    , next
                                    )
                                )
                    )

        prove arm local b =
            let
                specializeGoal =
                    Spec.substFormula variable arm.value

                assume h ( current, next ) =
                    emitChecked (NAssume h) next
                        |> Result.andThen (\( i, more ) -> extend current h i more)

                discharge h ( i, next ) =
                    emitChecked (NDischarge h i) next

                specialized =
                    List.map specializeGoal conditions
            in
            foldResult assume ( local, b ) specialized
                |> Result.andThen (\( current, next ) -> elaborateProofExpr current arm.env (specializeGoal goal) arm.proof next)
                |> Result.andThen (\result -> foldResult discharge result (List.reverse specialized))

        reapply ( _, hypothesis ) result =
            result |> Result.andThen (\( i, b ) -> emitChecked (NModusPonens i hypothesis) b)

        go arms reversed b =
            case arms of
                [] ->
                    let
                        vars =
                            List.map (\a -> ( a.ctor.name, a.vars )) branches.arms

                        rule =
                            NInduct (Typing.typeName branches.sort) (Binder variable branches.sort) body vars (List.reverse reversed)
                    in
                    emitChecked rule b
                        |> Result.andThen (\( i, next ) -> emitChecked (NForAllElim branches.scrut i) next)
                        |> Result.andThen
                            (\( i, next ) ->
                                case branches.scrut of
                                    EVar _ ->
                                        List.foldl reapply (Ok ( i, next )) dependent

                                    _ ->
                                        emitChecked (NRefl branches.scrut) next
                                            |> Result.andThen (\( j, out ) -> emitChecked (NModusPonens i j) out)
                            )

                arm :: rest ->
                    let
                        children =
                            Spec.inductionHypotheses (Spec.program ctx.prog) (Binder variable branches.sort) body arm.ctor.name arm.vars

                        start =
                            { ctx | hyps = independent, paramTypes = arm.env.bindings, recursive = List.map (specialize arm) ctx.recursive }
                    in
                    case List.foldl assumeIH (Ok ( start, b )) children |> Result.andThen (\( local, next ) -> prove arm local next) of
                        Ok ( i, next ) ->
                            go rest (i :: reversed) next

                        Err error ->
                            Err error
    in
    go branches.arms [] initial


wrapForAlls : Typing.Context -> List String -> Int -> Builder -> Result ProofError ( Int, Builder )
wrapForAlls types params idx b0 =
    List.foldr
        (\p res ->
            res |> Result.andThen (\( curIdx, bAcc ) -> emitChecked (NForAllIntro (Binder p (Dict.get p types |> Maybe.withDefault (Generic p))) curIdx) bAcc)
        )
        (Ok ( idx, b0 ))
        params


elaborateProofExpr : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateProofExpr ctx env goal rawExpr b0 =
    let
        expr =
            unwrapExpr rawExpr

        implication written inner expected b =
            case expected of
                FImplies p q ->
                    if written /= p then
                        Err (Failure "Written assumption differs from the required antecedent")

                    else
                        emitChecked (NAssume p) b
                            |> Result.andThen
                                (\( i, next ) ->
                                    extend ctx p i next |> Result.andThen (\( local, out ) -> elaborateProofExpr local env q (Node.value inner) out)
                                )
                            |> Result.andThen (\( i, next ) -> emitChecked (NDischarge p i) next)

                _ ->
                    Err (Failure "Expected an implication goal")

        read =
            lowerProp env >> Result.mapError Failure
    in
    case expr of
        CaseExpression cb ->
            proofBranches env cb
                |> Result.mapError Failure
                |> Result.andThen
                    (\branches ->
                        if branches.sort == Typing.bool then
                            elaborateBoolCase ctx goal branches b0

                        else
                            elaborateAdtCase ctx goal branches b0
                    )

        IfBlock cond yes no ->
            case goal of
                FAnd left right ->
                    let
                        test =
                            Tuple.first (lowerExpr env cond)
                    in
                    implication (FEq test (EBool True)) yes left b0
                        |> Result.andThen
                            (\( i, next ) ->
                                implication (FEq test (EBool False)) no right next
                                    |> Result.andThen (\( j, out ) -> emitChecked (NAndIntro i j) out)
                            )

                _ ->
                    Err (Failure "Expected both conditional proof paths")

        _ ->
            case proofCall env expr of
                Just ( "claim", [ prop, steps ] ) ->
                    read prop
                        |> Result.andThen
                            (\written ->
                                if written == goal then
                                    elaborateSteps ctx env goal (Node.value steps) b0

                                else
                                    Err (Failure "Written claim differs from the required proposition")
                            )

                Just ( "when", [ cond, inner ] ) ->
                    implication (FEq (Tuple.first (lowerExpr env cond)) (EBool True)) inner goal b0

                Just ( "assume", [ prop, inner ] ) ->
                    read prop |> Result.andThen (\written -> implication written inner goal b0)

                Just ( "trivial", [] ) ->
                    if goal == FTrue then
                        emitChecked NTrueIntro b0

                    else
                        Err (Failure "trivial proves only True")

                _ ->
                    Err (Failure "Unsupported proof expression")


elaborateSteps : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateSteps ctx env goal rawSteps b0 =
    case proofCall env rawSteps of
        Just ( "todo", [] ) ->
            Err (HoleError goal (List.map Tuple.first ctx.hyps))

        Just ( "refl", [] ) ->
            proveByCompute 300 ctx goal b0

        Just ( "compute", [ fuelNode ] ) ->
            case unwrapExpr (Node.value fuelNode) of
                Integer n ->
                    if Elm.validFuel n then
                        proveBounded n goal b0

                    else
                        Err (Failure "compute fuel outside the supported range")

                _ ->
                    Err (Failure "compute expects a nonnegative integer literal")

        Just ( "rewrite", [ proofRefNode, restNode ] ) ->
            elaborateRewrite False ctx env goal proofRefNode restNode b0

        Just ( "rewriteRev", [ proofRefNode, restNode ] ) ->
            elaborateRewrite True ctx env goal proofRefNode restNode b0

        Just ( "use", [ proofRefNode ] ) ->
            elaborateUse ctx env goal proofRefNode b0

        Just ( "split", [ lNode, rNode ] ) ->
            case goal of
                FAnd p q ->
                    elaborateSteps ctx env p (Node.value lNode) b0
                        |> Result.andThen
                            (\( pIdx, b1 ) ->
                                elaborateSteps ctx env q (Node.value rNode) b1
                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NAndIntro pIdx qIdx) b2)
                            )

                _ ->
                    Err (Failure "split requires a conjunction (`and`) goal")

        Just ( "left", [ sNode ] ) ->
            case goal of
                FOr p q ->
                    elaborateSteps ctx env p (Node.value sNode) b0
                        |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NOrLeft q pIdx) b1)

                _ ->
                    Err (Failure "left requires a disjunction (`or`) goal")

        Just ( "right", [ sNode ] ) ->
            case goal of
                FOr p q ->
                    elaborateSteps ctx env q (Node.value sNode) b0
                        |> Result.andThen (\( qIdx, b1 ) -> emitChecked (NOrRight p qIdx) b1)

                _ ->
                    Err (Failure "right requires a disjunction (`or`) goal")

        Just ( "impossible", [] ) ->
            emitContradiction ctx goal b0

        Just ( "discriminate", [ proofRefNode ] ) ->
            resolveEquality ctx env proofRefNode b0
                |> Result.andThen
                    (\( eqIdx, b1 ) ->
                        emitChecked (NCtorDisj eqIdx) b1
                            |> Result.andThen (\( fIdx, b2 ) -> emitChecked (NExFalso goal fIdx) b2)
                    )

        Just ( "inject", [ idxNode, proofRefNode, restNode ] ) ->
            elaborateInject ctx env goal idxNode proofRefNode restNode b0

        Just ( "byCases", [ condNode, tNode, fNode ] ) ->
            let
                ( condExpr, _ ) =
                    lowerExpr env condNode
            in
            elaborateByCases ctx env goal condExpr (Node.value tNode) (Node.value fNode) b0

        Just ( "induct", [ varNode ] ) ->
            case Tuple.first (lowerExpr env varNode) of
                EVar vName ->
                    proveByStructuralInduct 2 ctx vName goal b0

                _ ->
                    Err (Failure "induct expects a variable parameter")

        Just ( "natInduct", [ varNode, baseNode, stepNode ] ) ->
            case Tuple.first (lowerExpr env varNode) of
                EVar vName ->
                    elaborateNatInduct ctx env goal vName (Node.value baseNode) (Node.value stepNode) b0

                _ ->
                    Err (Failure "natInduct expects an Int variable")

        Just ( "omega", [] ) ->
            emitOmega ctx goal b0

        Just ( "simp", [ listNode ] ) ->
            elaborateSimp ctx env goal (Node.value listNode) b0

        Just ( "auto", [] ) ->
            proveFormulaAuto 5 ctx goal b0

        _ ->
            Err (Failure "Unrecognized Proof.Steps tactic")


elaborateInject : ProofCtx -> LowerEnv -> Formula -> Node Expression -> Node Expression -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateInject ctx env goal idxNode proofRef rest b =
    case unwrapExpr (Node.value idxNode) of
        Integer idx ->
            resolveEquality ctx env proofRef b
                |> Result.andThen (\( eq, next ) -> emitChecked (NCtorInj idx eq) next)
                |> Result.andThen
                    (\( i, next ) ->
                        case Array.get i next.facts of
                            Nothing ->
                                Err (Failure "Missing injection result")

                            Just fact ->
                                elaborateSteps { ctx | hyps = ( Spec.conclusionOf fact, i ) :: ctx.hyps } env goal (Node.value rest) next
                    )

        _ ->
            Err (Failure "inject expects a nonnegative integer literal")


proveBounded : Int -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveBounded fuel goal b =
    case goal of
        FTrue ->
            emitChecked NTrueIntro b

        FForAll x body ->
            proveBounded fuel body b |> Result.andThen (\( i, next ) -> emitChecked (NForAllIntro x i) next)

        FEval a z ->
            emitEvalChain fuel a z b

        FEq a z ->
            let
                ( left, l ) =
                    reduceToNormal b.prog fuel a

                ( right, r ) =
                    reduceToNormal b.prog fuel z
            in
            if Elm.equivalent l r then
                emitChecked (NCompute left right a z) b

            else
                Err (Failure "compute exhausted its explicit reduction budget")

        _ ->
            Err (Failure "compute requires an equality or evaluation goal")


elaborateByCases : ProofCtx -> LowerEnv -> Formula -> Expr -> Expression -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateByCases ctx env goal condExpr trueSteps falseSteps b0 =
    let
        hTFormula =
            FEq condExpr (EBool True)

        hFFormula =
            FEq condExpr (EBool False)
    in
    emitChecked (NAssume hTFormula) b0
        |> Result.andThen
            (\( hT, b1 ) ->
                elaborateSteps { ctx | hyps = ( hTFormula, hT ) :: ctx.hyps } env goal trueSteps b1
                    |> Result.andThen
                        (\( tIdx, b2 ) ->
                            emitChecked (NAssume hFFormula) b2
                                |> Result.andThen
                                    (\( hF, b3 ) ->
                                        elaborateSteps { ctx | hyps = ( hFFormula, hF ) :: ctx.hyps } env goal falseSteps b3
                                            |> Result.andThen (\( fIdx, b4 ) -> emitChecked (NBoolCases condExpr tIdx fIdx) b4)
                                    )
                        )
            )


elaborateNatInduct : ProofCtx -> LowerEnv -> Formula -> String -> Expression -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateNatInduct ctx env goal varName baseSteps stepSteps b0 =
    -- Goal may be `0 <= n == True => P(n)` OR `P(n)` under assumption `0 <= n == True` in ctx.hyps
    let
        nonNegHyp =
            FEq (EPrim PLe [ EInt 0, EVar varName ]) (EBool True)

        ( bodyGoal, wrapImplies ) =
            case goal of
                FImplies p q ->
                    if p == nonNegHyp then
                        ( q, True )

                    else
                        ( goal, False )

                _ ->
                    ( goal, False )

        baseGoal =
            Spec.substFormula varName (EInt 0) bodyGoal

        stepGoal =
            Spec.substFormula varName (EPrim PAdd [ EVar varName, EInt 1 ]) bodyGoal
    in
    elaborateSteps ctx env baseGoal baseSteps b0
        |> Result.andThen
            (\( baseIdx, b1 ) ->
                emitChecked (NAssume nonNegHyp) b1
                    |> Result.andThen
                        (\( hNN, b2 ) ->
                            emitChecked (NAssume bodyGoal) b2
                                |> Result.andThen
                                    (\( hIH, b3 ) ->
                                        let
                                            ctxStep =
                                                { ctx | hyps = ( bodyGoal, hIH ) :: ( nonNegHyp, hNN ) :: ctx.hyps, recursive = [ At (List.map EVar ctx.selfParams) hIH ] }
                                        in
                                        elaborateSteps ctxStep env stepGoal stepSteps b3
                                            |> Result.andThen
                                                (\( stepIdx, b4 ) ->
                                                    emitChecked (NNatInduct varName bodyGoal baseIdx stepIdx) b4
                                                        |> Result.andThen
                                                            (\( natIdx, b5 ) ->
                                                                emitChecked (NForAllElim (EVar varName) natIdx) b5
                                                                    |> Result.andThen
                                                                        (\( impIdx, b6 ) ->
                                                                            if wrapImplies then
                                                                                Ok ( impIdx, b6 )

                                                                            else
                                                                                case findHyp nonNegHyp ctx.hyps of
                                                                                    Just nnIdx ->
                                                                                        emitChecked (NModusPonens impIdx nnIdx) b6

                                                                                    Nothing ->
                                                                                        emitOmega ctx nonNegHyp b6
                                                                                            |> Result.andThen (\( nnIdx, b7 ) -> emitChecked (NModusPonens impIdx nnIdx) b7)
                                                                        )
                                                            )
                                                )
                                    )
                        )
            )


elaborateRewrite : Bool -> ProofCtx -> LowerEnv -> Formula -> Node Expression -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateRewrite reverse ctx env goal proofRefNode restNode b0 =
    resolveEquality ctx env proofRefNode b0
        |> Result.andThen
            (\( rawEqIdx, b1 ) ->
                let
                    maybeFlip =
                        if reverse then
                            emitChecked (NSym rawEqIdx) b1

                        else
                            Ok ( rawEqIdx, b1 )
                in
                maybeFlip
                    |> Result.andThen
                        (\( eqIdx, b2 ) ->
                            case Array.get eqIdx b2.facts |> Maybe.map Spec.conclusionOf of
                                Just (FEq lhs rhs) ->
                                    rewriteAll Explicit [ ( eqIdx, lhs, rhs ) ] (\_ g -> elaborateSteps ctx env g (Node.value restNode)) goal b2

                                Just other ->
                                    Err (Failure ("rewrite expects an equality proof, got: " ++ Spec.formulaToString other))

                                Nothing ->
                                    Err (Failure "Invalid rewrite fact index")
                        )
            )


elaborateUse : ProofCtx -> LowerEnv -> Formula -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateUse ctx env goal proofRefNode b0 =
    resolveProofRef ctx env proofRefNode b0
        |> Result.andThen
            (\( refIdx, b1 ) ->
                case Array.get refIdx b1.facts |> Maybe.map Spec.conclusionOf of
                    Just concl ->
                        if concl == goal then
                            Ok ( refIdx, b1 )

                        else
                            -- Try computing equivalence or Modus Ponens on implication
                            bridgeFactToGoal ctx refIdx concl goal b1

                    Nothing ->
                        Err (Failure "Invalid lemma reference")
            )


elaborateSimp : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateSimp ctx env goal listExpr b0 =
    let
        resolve item ( reversed, b ) =
            resolveEquality ctx env item b
                |> Result.andThen
                    (\( i, next ) ->
                        case Array.get i next.facts |> Maybe.map Spec.conclusionOf of
                            Just (FEq lhs rhs) ->
                                Ok ( ( i, lhs, rhs ) :: reversed, next )

                            _ ->
                                Err (Failure "simp requires verified equality lemmas")
                    )
    in
    case unwrapExpr listExpr of
        ListExpr items ->
            foldResult resolve ( [], b0 ) items
                |> Result.andThen (\( rev, b ) -> rewriteAll Explicit (List.reverse rev) (\_ -> proveFormulaAuto 1 ctx) goal b)

        _ ->
            Err (Failure "simp expects a literal list of lemmas")


resolveEquality : ProofCtx -> LowerEnv -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
resolveEquality ctx env node b =
    resolveProofRef ctx env node b
        |> Result.andThen (\( i, next ) -> dischargeImplications ctx i next)


resolveProofRef : ProofCtx -> LowerEnv -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
resolveProofRef ctx env refNode b0 =
    case unrollApp (Tuple.first (lowerExpr env refNode)) of
        ( EGlobal refName, args ) ->
            if refName == ctx.selfName then
                firstJust (recursiveReference ctx args b0) ctx.recursive
                    |> Maybe.withDefault (Err (Failure "Recursive proof call must use the strict structural subterm or natural predecessor in its original argument position"))

            else
                case Dict.get refName ctx.lemmas of
                    Just lemma ->
                        spliceLemma lemma b0
                            |> Result.andThen (instantiateWithArgs args)

                    Nothing ->
                        Err (Failure ("Unknown or unverified proof/lemma reference " ++ refName ++ " (circular or out-of-order references are forbidden)"))

        _ ->
            Err (Failure "Proof reference must name a verified lemma or induction hypothesis")


{-| A nested call has two proof obligations. The actual arguments must
match the original parameter vector, and the chosen child must occur in
the case value. The latter is proved by primitive evaluation steps.
-}
recursiveReference : ProofCtx -> List Expr -> Builder -> RecursiveCall -> Maybe (Result ProofError ( Int, Builder ))
recursiveReference ctx args b call =
    let
        argument parent =
            let
                pairs =
                    List.map2 Tuple.pair ctx.selfParams args
            in
            if List.length args == List.length ctx.selfParams && List.all (\( x, actual ) -> x == parent || actual == EVar x) pairs then
                firstJust
                    (\( name, actual ) ->
                        if name == parent then
                            Just actual

                        else
                            Nothing
                    )
                    pairs

            else
                Nothing

        locate child prefix value =
            case value of
                ECtor "::" [ h, t ] ->
                    if h == child then
                        Just ( [ child, Elm.listFrom (List.reverse prefix) (ECtor "[]" []), t ], List.length prefix + 1 )

                    else
                        locate child (h :: prefix) t

                _ ->
                    Nothing

        instance child guard =
            case guard of
                FForAll _ (FForAll _ (FForAll _ (FImplies (FEval _ children) _))) ->
                    locate child [] children

                FForAll _ (FImplies (FEval _ (ECtor "Just" [ value ])) _) ->
                    if child == value then
                        Just ( [ child ], 0 )

                    else
                        Nothing

                _ ->
                    Nothing

        apply idx ( terms, fuel ) =
            instantiateWithArgs terms ( idx, b )
                |> Result.andThen
                    (\( i, next ) ->
                        case Array.get i next.facts |> Maybe.map Spec.conclusionOf of
                            Just (FImplies (FEval start end) _) ->
                                emitEvalChain fuel start end next
                                    |> Result.andThen (\( j, out ) -> emitChecked (NModusPonens i j) out)

                            _ ->
                                Err (Failure "Expected a guarded induction hypothesis")
                    )
    in
    case call of
        At expected i ->
            if args == expected then
                Just (Ok ( i, b ))

            else
                Nothing

        InContainer parent guard ->
            Maybe.map2 apply
                (findHyp guard ctx.hyps)
                (argument parent |> Maybe.andThen (\child -> instance child guard))


instantiateWithArgs : List Expr -> ( Int, Builder ) -> Result ProofError ( Int, Builder )
instantiateWithArgs args initial =
    foldResult (\arg ( idx, b ) -> emitChecked (NForAllElim arg idx) b) initial args


dischargeImplications : ProofCtx -> Int -> Builder -> Result ProofError ( Int, Builder )
dischargeImplications ctx idx b0 =
    case Array.get idx b0.facts |> Maybe.map Spec.conclusionOf of
        Just (FImplies p _) ->
            let
                premise =
                    case findHyp p ctx.hyps of
                        Just i ->
                            Ok ( i, b0 )

                        Nothing ->
                            proveFormulaAuto 1 ctx p b0
            in
            case premise of
                Err _ ->
                    Ok ( idx, b0 )

                Ok ( pIdx, b ) ->
                    case emitChecked (NModusPonens idx pIdx) b of
                        Ok ( nextIdx, next ) ->
                            dischargeImplications ctx nextIdx next

                        Err error ->
                            Err error

        _ ->
            Ok ( idx, b0 )


{-| When applying a quantified induction hypothesis, unfold the left
application until its argument corresponding to the quantified variable is
visible. The kernel checks both specialization and the two conversions.
-}
usePointwise : ProofCtx -> Int -> Binder -> Formula -> Maybe Binder -> Formula -> Builder -> Result ProofError ( Int, Builder )
usePointwise ctx idx from premise to target b =
    case ( premise, target ) of
        ( FEq lhs _, FEq actual _ ) ->
            let
                ( fn, args ) =
                    unrollApp lhs

                find remaining current =
                    let
                        ( head, received ) =
                            unrollApp current

                        candidate =
                            if head == fn && List.length received == List.length args then
                                List.map2 Tuple.pair args received
                                    |> firstJust
                                        (\( formal, supplied ) ->
                                            if formal == EVar from.name then
                                                Just supplied

                                            else
                                                Nothing
                                        )

                            else
                                Nothing

                        next () =
                            if remaining <= 0 then
                                Nothing

                            else
                                Check.boundedStep Elm.stepRaw ctx.prog current |> Maybe.andThen (find (remaining - 1))
                    in
                    case candidate of
                        Just value ->
                            if Elm.subst from.name value lhs == current then
                                Just value

                            else
                                next ()

                        Nothing ->
                            next ()
            in
            case find 12 actual of
                Nothing ->
                    Err (Failure "No matching pointwise specialization")

                Just arg ->
                    emitChecked (NForAllElim arg idx) b
                        |> Result.andThen
                            (\( i, next ) ->
                                bridgeFactToGoal ctx i (Spec.substFormula from.name arg premise) target next
                            )
                        |> Result.andThen
                            (\( i, next ) ->
                                case to of
                                    Nothing ->
                                        Ok ( i, next )

                                    Just binder ->
                                        emitChecked (NForAllIntro binder i) next
                            )

        _ ->
            Err (Failure "Expected pointwise equality")


bridgeFactToGoal : ProofCtx -> Int -> Formula -> Formula -> Builder -> Result ProofError ( Int, Builder )
bridgeFactToGoal ctx factIdx factConcl goal b0 =
    case ( factConcl, goal ) of
        ( FImplies p q, _ ) ->
            if q == goal then
                proveFormulaAuto 2 ctx p b0
                    |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NModusPonens factIdx pIdx) b1)

            else
                proveFormulaAuto 2 ctx p b0
                    |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NModusPonens factIdx pIdx) b1)
                    |> Result.andThen (\( qIdx, b2 ) -> bridgeFactToGoal ctx qIdx q goal b2)

        ( FForAll y yBody, FForAll x xBody ) ->
            -- Alpha-convert / discharge inner implications under universal quantifier!
            emitChecked (NForAllElim (EVar x.name) factIdx) b0
                |> Result.andThen
                    (\( instIdx, b1 ) ->
                        let
                            instConcl =
                                Spec.substFormula y.name (EVar x.name) yBody
                        in
                        if instConcl == xBody then
                            emitChecked (NForAllIntro x instIdx) b1

                        else
                            bridgeFactToGoal ctx instIdx instConcl xBody b1
                                |> Result.andThen (\( bodyIdx, b2 ) -> emitChecked (NForAllIntro x bodyIdx) b2)
                    )
                |> resultOrElse (\() -> usePointwise ctx factIdx y yBody (Just x) xBody b0)

        ( FForAll y yBody, FEq _ _ ) ->
            usePointwise ctx factIdx y yBody Nothing goal b0

        ( FEq a b, FEq c d ) ->
            -- Try bridging c == a via Compute, then a == b, then b == d via Compute
            emitComputeEq 200 c a b0
                |> resultOrElse (\() -> convert c a b0)
                |> Result.andThen
                    (\( caIdx, b1 ) ->
                        emitComputeEq 200 b d b1
                            |> resultOrElse (\() -> convert b d b1)
                            |> Result.andThen
                                (\( bdIdx, b2 ) ->
                                    emitChecked (NTrans caIdx factIdx) b2
                                        |> Result.andThen (\( cbIdx, b3 ) -> emitChecked (NTrans cbIdx bdIdx) b3)
                                )
                    )

        _ ->
            Err (Failure ("Lemma conclusion `" ++ Spec.formulaToString factConcl ++ "` does not match goal `" ++ Spec.formulaToString goal ++ "`"))
