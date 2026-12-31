module Course.Engine exposing
    ( Attack(..)
    , Audit(..)
    , Evidence
    , File
    , Kind(..)
    , NodeView
    , Report
    , Row
    , Step
    , Target(..)
    , Verdict(..)
    , accepts
    , audit
    , nodes
    , run
    , tamper
    , trace
    )

{-| The course talks to elm-prove through this one module. Nothing here is a
re-implementation: `run` is the prover's own `verifyProjectFor`, `trace`
replays a certificate through the kernel's own `Spec.step`, and `accepts` is
the checker's own `Check.accept`.
-}

import Array exposing (Array)
import Dict
import Prover.Check as Check exposing (CertNode(..), Certificate)
import Prover.Elm as Elm
import Prover.Lower as Lower
import Prover.Numeric as Numeric
import Prover.Obligations as Obligations
import Prover.Prove as Prove
import Prover.Spec as Spec exposing (Formula, IntAxiom(..), Rule(..), Theorem)
import Prover.Verification as Verification exposing (ProofResult(..))


type alias File =
    { path : String
    , content : String
    }


type Target
    = Exact
    | JavaScript
    | EcoNative


type Kind
    = Theorem
    | Measure
    | Contract


type alias Row =
    { name : String
    , kind : Kind
    , goal : String
    , verdict : Verdict
    }


type Verdict
    = Verified Evidence
    | Unproved String
    | Registered


type alias Evidence =
    { goal : Formula
    , certificate : Certificate
    , primitiveSteps : Int
    }


type alias Report =
    { rows : List Row
    , errors : List String
    , unproven : List String
    }


type alias Step =
    { rule : String
    , premises : List Int
    , assumptions : List String
    , conclusion : String
    }


run : Target -> List File -> Report
run target files =
    let
        report =
            Prove.verifyProjectFor (numeric target) files
    in
    { rows = report.results |> List.map row
    , errors = report.errors
    , unproven =
        report.program.funcs
            |> Dict.values
            |> List.filter (.isTotal >> not)
            |> List.map .name
            |> List.filter (String.startsWith "Basics." >> not)
    }


row : ProofResult -> Row
row result =
    case result of
        Rejected source kind goal message ->
            { name = source.name
            , kind = kindOf kind
            , goal = goal
            , verdict = Unproved message
            }

        Verification.Registered source description ->
            { name = source.name
            , kind = Theorem
            , goal = description
            , verdict = Registered
            }

        Verification.Verified proof ->
            let
                evidence =
                    Verification.details proof
            in
            { name = evidence.source.name
            , kind = kindOf evidence.kind
            , goal = Spec.formulaToString evidence.certificate.goal
            , verdict =
                Verified
                    { goal = evidence.certificate.goal
                    , certificate = evidence.certificate
                    , primitiveSteps = evidence.specStepCount
                    }
            }


kindOf : Verification.Kind -> Kind
kindOf kind =
    case kind of
        Verification.TheoremProof ->
            Theorem

        Verification.Measure ->
            Measure

        Verification.Contract ->
            Contract


numeric : Target -> Numeric.Target
numeric target =
    case target of
        Exact ->
            Numeric.Exact

        JavaScript ->
            Numeric.JavaScript

        EcoNative ->
            Numeric.EcoNative


{-| The environment a certificate is checked against: the lowered program
with every proven termination measure admitted, exactly as the prover builds
it before it looks at a single theorem.
-}
environment : Target -> List File -> Result String Spec.Environment
environment target files =
    Lower.parseAllFiles files
        |> Result.andThen (Lower.lowerFor (numeric target))
        |> Result.mapError (String.join "\n")
        |> Result.map
            (\( lowered, scripts ) ->
                Obligations.classify (Spec.program lowered) scripts.declarations
                    |> .measures
                    |> Obligations.processMeasures Verification.Generate lowered
                    |> Tuple.first
            )


{-| Does the checker accept this certificate as a proof of this goal?
-}
accepts : Target -> List File -> Formula -> Certificate -> Result String Bool
accepts target files goal certificate =
    environment target files
        |> Result.map (\env -> Check.accept env goal certificate)


{-| Every primitive kernel step of a certificate, with the theorem each one
produced. `Nothing` in the result means the kernel refused that step.
-}
trace : Target -> List File -> Certificate -> Result String (List Step)
trace target files certificate =
    environment target files
        |> Result.andThen
            (\env ->
                Check.expandToSpec env certificate
                    |> Result.fromMaybe "The certificate does not expand into kernel steps."
                    |> Result.andThen (replay env)
            )


replay : Spec.Environment -> List ( Rule, List Int ) -> Result String (List Step)
replay env steps =
    let
        advance ( rule, premises ) state =
            state
                |> Result.andThen
                    (\( table, done ) ->
                        premises
                            |> List.map (\index -> Array.get index table)
                            |> List.foldr (Maybe.map2 (::)) (Just [])
                            |> Maybe.andThen (Spec.step env rule)
                            |> Result.fromMaybe ("The kernel refused step " ++ String.fromInt (Array.length table) ++ ".")
                            |> Result.map (\theorem -> ( Array.push theorem table, describe rule premises theorem :: done ))
                    )
    in
    steps
        |> List.foldl advance (Ok ( Array.empty, [] ))
        |> Result.map (Tuple.second >> List.reverse)


describe : Rule -> List Int -> Theorem -> Step
describe rule premises theorem =
    { rule = ruleName rule
    , premises = premises
    , assumptions = Spec.assumptionsOf theorem |> List.map Spec.formulaToString
    , conclusion = Spec.conclusionOf theorem |> Spec.formulaToString
    }


ruleName : Rule -> String
ruleName rule =
    case rule of
        RTrueIntro ->
            "TrueIntro"

        RAssume _ ->
            "Assume"

        RDischarge _ ->
            "Discharge"

        RModusPonens ->
            "ModusPonens"

        RAndIntro ->
            "AndIntro"

        RAndLeft ->
            "AndLeft"

        RAndRight ->
            "AndRight"

        ROrLeft _ ->
            "OrLeft"

        ROrRight _ ->
            "OrRight"

        ROrElim ->
            "OrElim"

        RNotIntro _ ->
            "NotIntro"

        RNotElim ->
            "NotElim"

        RExFalso _ ->
            "ExFalso"

        RRefl _ ->
            "Refl"

        RSym ->
            "Sym"

        RTrans ->
            "Trans"

        RStepTotal _ ->
            "StepTotal"

        RStepRaw _ ->
            "StepRaw"

        RDelta _ ->
            "Delta"

        REvalRefl _ ->
            "EvalRefl"

        REvalTrans ->
            "EvalTrans"

        RFinish ->
            "Finish"

        RSubst _ _ ->
            "Subst"

        RCtorDisj ->
            "CtorDisj"

        RCtorInj _ ->
            "CtorInj"

        RForAllIntro _ ->
            "ForAllIntro"

        RForAllElim _ ->
            "ForAllElim"

        RExistsIntro _ _ _ ->
            "ExistsIntro"

        RInduct _ _ _ _ ->
            "Induct"

        RNatInduct _ _ ->
            "NatInduct"

        RBoolCases _ ->
            "BoolCases"

        RIntAxiom _ ->
            "IntAxiom"


{-| The verdict of the checker, with the reason when it says no. The four
reasons are the four things `Check.accept` and `Spec.prove` look at, in order.
-}
type Audit
    = Accepted
    | GoalMismatch
    | DoesNotExpand
    | StepRefused Int String
    | NotClosed (List String)


audit : Target -> List File -> Formula -> Certificate -> Result String Audit
audit target files goal certificate =
    environment target files
        |> Result.map
            (\env ->
                if certificate.goal /= goal then
                    GoalMismatch

                else
                    case Check.expandToSpec env certificate of
                        Nothing ->
                            DoesNotExpand

                        Just steps ->
                            judge env goal steps
            )


judge : Spec.Environment -> Formula -> List ( Rule, List Int ) -> Audit
judge env goal steps =
    let
        advance ( rule, premises ) state =
            state
                |> Result.andThen
                    (\table ->
                        premises
                            |> List.map (\index -> Array.get index table)
                            |> List.foldr (Maybe.map2 (::)) (Just [])
                            |> Maybe.andThen (Spec.step env rule)
                            |> Result.fromMaybe (StepRefused (Array.length table) (ruleName rule))
                            |> Result.map (\theorem -> Array.push theorem table)
                    )
    in
    case List.foldl advance (Ok Array.empty) steps of
        Err refusal ->
            refusal

        Ok table ->
            case Array.get (Array.length table - 1) table of
                Nothing ->
                    NotClosed []

                Just theorem ->
                    if Spec.closed goal theorem then
                        Accepted

                    else
                        NotClosed (Spec.assumptionsOf theorem |> List.map Spec.formulaToString)


{-| Ways to hand the checker a certificate that is not an honest proof.
-}
type Attack
    = Honest
    | DropLastNode
    | StarveFuel
    | SwapGoal
    | AssumeTheGoal
    | MisuseRule


tamper : Attack -> Certificate -> Certificate
tamper attack certificate =
    case attack of
        Honest ->
            certificate

        DropLastNode ->
            { certificate | nodes = List.take (List.length certificate.nodes - 1) certificate.nodes }

        StarveFuel ->
            { certificate | nodes = starve certificate.nodes }

        SwapGoal ->
            { certificate | goal = Spec.FTrue }

        AssumeTheGoal ->
            { certificate | nodes = [ NAssume certificate.goal ] }

        MisuseRule ->
            { certificate | nodes = certificate.nodes ++ [ NTrans 0 0 ] }


starve : List CertNode -> List CertNode
starve certificate =
    case certificate of
        (NCompute left right lhs rhs) :: rest ->
            if left > 0 then
                NCompute (left - 1) right lhs rhs :: rest

            else
                NCompute left right lhs rhs :: starve rest

        other :: rest ->
            other :: starve rest

        [] ->
            []


type alias NodeView =
    { rule : String
    , uses : List Int
    , detail : String
    }


nodes : Certificate -> List NodeView
nodes certificate =
    List.map node certificate.nodes


node : CertNode -> NodeView
node certNode =
    case certNode of
        NTrueIntro ->
            NodeView "TrueIntro" [] ""

        NAssume formula ->
            NodeView "Assume" [] (Spec.formulaToString formula)

        NDischarge formula index ->
            NodeView "Discharge" [ index ] (Spec.formulaToString formula)

        NModusPonens first second ->
            NodeView "ModusPonens" [ first, second ] ""

        NAndIntro first second ->
            NodeView "AndIntro" [ first, second ] ""

        NAndLeft index ->
            NodeView "AndLeft" [ index ] ""

        NAndRight index ->
            NodeView "AndRight" [ index ] ""

        NOrLeft formula index ->
            NodeView "OrLeft" [ index ] (Spec.formulaToString formula)

        NOrRight formula index ->
            NodeView "OrRight" [ index ] (Spec.formulaToString formula)

        NOrElim first second third ->
            NodeView "OrElim" [ first, second, third ] ""

        NNotIntro formula index ->
            NodeView "NotIntro" [ index ] (Spec.formulaToString formula)

        NNotElim first second ->
            NodeView "NotElim" [ first, second ] ""

        NExFalso formula index ->
            NodeView "ExFalso" [ index ] (Spec.formulaToString formula)

        NRefl expr ->
            NodeView "Refl" [] (Elm.exprToString expr)

        NSym index ->
            NodeView "Sym" [ index ] ""

        NTrans first second ->
            NodeView "Trans" [ first, second ] ""

        NCompute left right lhs rhs ->
            NodeView "Compute"
                []
                (String.concat
                    [ "run "
                    , Elm.exprToString lhs
                    , " for "
                    , String.fromInt left
                    , " steps and "
                    , Elm.exprToString rhs
                    , " for "
                    , String.fromInt right
                    ]
                )

        NStepTotal expr ->
            NodeView "StepTotal" [] (Elm.exprToString expr)

        NStepRaw expr ->
            NodeView "StepRaw" [] (Elm.exprToString expr)

        NDelta expr ->
            NodeView "Delta" [] (Elm.exprToString expr)

        NEvalRefl expr ->
            NodeView "EvalRefl" [] (Elm.exprToString expr)

        NEvalTrans first second ->
            NodeView "EvalTrans" [ first, second ] ""

        NFinish index ->
            NodeView "Finish" [ index ] ""

        NSubst variable formula first second ->
            NodeView "Subst" [ first, second ] ("at " ++ variable ++ " in " ++ Spec.formulaToString formula)

        NCtorDisj index ->
            NodeView "CtorDisj" [ index ] ""

        NCtorInj field index ->
            NodeView "CtorInj" [ index ] ("field " ++ String.fromInt field)

        NForAllIntro binder index ->
            NodeView "ForAllIntro" [ index ] binder.name

        NForAllElim expr index ->
            NodeView "ForAllElim" [ index ] (Elm.exprToString expr)

        NExistsIntro expr binder _ index ->
            NodeView "ExistsIntro" [ index ] (binder.name ++ " = " ++ Elm.exprToString expr)

        NInduct _ binder _ _ branches ->
            NodeView "Induct" branches ("on " ++ binder.name)

        NNatInduct variable _ base step ->
            NodeView "NatInduct" [ base, step ] ("on " ++ variable)

        NBoolCases expr whenTrue whenFalse ->
            NodeView "BoolCases" [ whenTrue, whenFalse ] (Elm.exprToString expr)

        NIntAxiom axiom ->
            NodeView "IntAxiom" [] (axiomName axiom)


axiomName : IntAxiom -> String
axiomName axiom =
    case axiom of
        AxAddZeroRight _ ->
            "a + 0 == a"

        AxAddZeroLeft _ ->
            "0 + a == a"

        AxAddComm _ _ ->
            "a + b == b + a"

        AxAddAssoc _ _ _ ->
            "(a + b) + c == a + (b + c)"

        AxSubSelf _ ->
            "a - a == 0"

        AxSubAdd _ _ ->
            "(a - b) + b == a"

        AxAddSub _ _ ->
            "(a + b) - b == a"

        AxLeRefl _ ->
            "a <= a"

        AxLeTrans _ _ _ ->
            "a <= b and b <= c give a <= c"

        AxLeAntisym _ _ ->
            "a <= b and b <= a give a == b"

        AxLeAddMono _ _ _ ->
            "a <= b gives a + c <= b + c"

        AxLeAddCancel _ _ _ ->
            "a + c <= b + c gives a <= b"

        AxLtToLeSucc _ _ ->
            "a < b gives a + 1 <= b"

        AxLeSuccToLt _ _ ->
            "a + 1 <= b gives a < b"

        AxLtToLe _ _ ->
            "a < b gives a <= b"

        AxNotLeToGt _ _ ->
            "a <= b being False gives b < a"

        AxNotLtToLe _ _ ->
            "a < b being False gives b <= a"

        AxGtToLt _ _ ->
            "a > b is b < a"

        AxGeToLe _ _ ->
            "a >= b is b <= a"

        AxEqBoolTrue _ _ ->
            "a == b being True gives a equal to b"

        AxEqBoolFalse _ _ ->
            "a == b being False gives a different from b"

        AxEqBoolRefl _ ->
            "a == a is True"

        AxNotBool _ ->
            "not (not b) == b"
