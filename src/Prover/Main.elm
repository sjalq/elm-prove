port module Prover.Main exposing
    ( Command(..)
    , Report
    , Row
    , decodeBundle
    , decodeCertificate
    , encodeBundle
    , encodeCertificate
    , encodeReport
    , main
    , runCommand
    )

{-| Headless `Platform.worker` bridge for the `elm-prove` CLI.

Exposes JSON ports for three commands:

  - `check` verifies application and proof modules and can export certificates
  - `self-check` verifies the semantics, types, kernel and checker against pinned statements
  - `replay` reconstructs source obligations and checks all their certificates without proof search

-}

import Dict
import Json.Decode as JD exposing (Decoder)
import Json.Encode as JE
import Prover.Check exposing (CertNode(..), Certificate)
import Prover.Elm as Elm exposing (Binder, Expr(..), Pattern(..), PrimOp(..), Sort(..))
import Prover.Input as Input
import Prover.Int64 as I
import Prover.Lower exposing (SourceFile)
import Prover.Numeric as Num
import Prover.Prove as Prove
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..))
import Prover.Targets as Targets exposing (Targets(..))
import Prover.Verification exposing (Kind(..), ProofResult(..), Status(..), VerifyReport, details, status)


port request : (JE.Value -> msg) -> Sub msg


port response : JE.Value -> Cmd msg


type alias Flags =
    ()


type alias Model =
    ()


type Msg
    = GotRequest JE.Value


main : Program Flags Model Msg
main =
    Platform.worker
        { init = \_ -> ( (), Cmd.none )
        , update = update
        , subscriptions = \_ -> request GotRequest
        }


update : Msg -> Model -> ( Model, Cmd Msg )
update msg model =
    case msg of
        GotRequest val ->
            ( model, response (handleRequest val) )


type Command
    = CmdCheck { targets : Targets (), requireSpec : Bool, includeCertificates : Bool, files : List SourceFile }
    | CmdSelfCheck { includeCertificates : Bool, files : List SourceFile }
    | CmdReplay { requireSpec : Bool, files : List SourceFile, entries : Targets (List ReplayEntry) }


type alias ReplayEntry =
    { name : String
    , certificate : Certificate
    }


handleRequest : JE.Value -> JE.Value
handleRequest raw =
    case JD.decodeValue decodeCommand raw of
        Err err ->
            JE.object
                [ ( "ok", JE.bool False )
                , ( "results", JE.list identity [] )
                , ( "errors", JE.list JE.string [ "Invalid CLI request JSON: " ++ Input.problem err ] )
                ]

        Ok command ->
            encodeReport (runCommand command)


runCommand : Command -> Targets Report
runCommand command =
    case command of
        CmdCheck req ->
            Targets.map (\target () -> summarize req.requireSpec req.includeCertificates (Prove.verifyProjectFor target req.files)) req.targets

        CmdSelfCheck req ->
            Single Num.Exact (summarize True req.includeCertificates (Prove.verifySelfCheck req.files))

        CmdReplay req ->
            Targets.map (\target entries -> summarize req.requireSpec False (Prove.replayProjectFor target req.files entries)) req.entries



-- REQUEST & REPORT CODECS


optionalBool : String -> Decoder Bool
optionalBool name =
    JD.keyValuePairs JD.value
        |> JD.andThen
            (\fields ->
                if List.any (\( k, _ ) -> k == name) fields then
                    JD.field name JD.bool

                else
                    JD.succeed False
            )


safeInt : Decoder Int
safeInt =
    JD.int
        |> JD.andThen
            (\i ->
                if Elm.isSafeInt i && not (i == 0 && 1 / toFloat i < 0) then
                    JD.succeed i

                else
                    JD.fail "Expected a safe integer"
            )


{-| Wide native results cross JSON as signed, canonical decimal strings.
A round trip rejects aliases and values that wrapped during parsing.
-}
wideInt : Decoder Expr
wideInt =
    let
        value s =
            let
                digit c =
                    Char.toCode c - Char.toCode '0'

                negative =
                    String.startsWith "-" s

                digits =
                    String.toList
                        (if negative then
                            String.dropLeft 1 s

                         else
                            s
                        )

                step n acc =
                    Maybe.map3 (\x base d -> I.add (I.multiply x base) d) acc (I.fromSafe 10) (I.fromSafe (digit n))
            in
            if String.length s > 20 then
                Nothing

            else
                List.foldl step (Just I.zero) digits
                    |> Maybe.map
                        (if negative then
                            I.opposite

                         else
                            identity
                        )
    in
    JD.string
        |> JD.andThen
            (\s ->
                case value s of
                    Just n ->
                        if I.toSafe n == Nothing && I.toString n == s then
                            JD.succeed (EWide n)

                        else
                            JD.fail "Expected a canonical wide signed integer"

                    Nothing ->
                        JD.fail "Invalid native integer"
            )


fuel : Decoder Int
fuel =
    safeInt
        |> JD.andThen
            (\i ->
                if Elm.validFuel i then
                    JD.succeed i

                else
                    JD.fail "Invalid reduction fuel"
            )


scalar : Decoder Char
scalar =
    JD.string
        |> JD.andThen
            (\s ->
                case String.uncons s of
                    Just ( ch, "" ) ->
                        if Elm.validScalar ch then
                            JD.succeed ch

                        else
                            JD.fail "Invalid Unicode scalar"

                    -- fallback-ok: A character must contain exactly one scalar.
                    _ ->
                        JD.fail "Expected one character"
            )


scalarString : Decoder String
scalarString =
    JD.string
        |> JD.andThen
            (\s ->
                if Elm.validString s then
                    JD.succeed s

                else
                    JD.fail "Invalid Unicode scalar"
            )


decodeCommand : Decoder Command
decodeCommand =
    let
        command cmd rs ic requested =
            let
                files =
                    JD.field "files" (JD.list decodeSourceFile)
            in
            case cmd of
                "check" ->
                    JD.map (\fs -> CmdCheck { targets = Targets.check requested, requireSpec = rs, includeCertificates = ic, files = fs }) files

                "self-check" ->
                    if requested == Nothing then
                        JD.map (\fs -> CmdSelfCheck { includeCertificates = ic, files = fs }) files

                    else
                        JD.fail "self-check uses the pinned mathematical interpretation"

                "replay" ->
                    decodeBundle rs requested

                other ->
                    JD.fail ("Unknown command: " ++ other)
    in
    JD.map4 command
        (JD.field "command" JD.string)
        (optionalBool "requireSpec")
        (optionalBool "includeCertificates")
        Targets.request
        |> JD.andThen identity


decodeBundle : Bool -> Maybe (Targets ()) -> Decoder Command
decodeBundle requireSpec requested =
    JD.map2 (\fs es -> CmdReplay { requireSpec = requireSpec, files = fs, entries = es })
        (JD.field "files" (JD.list decodeSourceFile))
        (Targets.decode requested (JD.list decodeReplayEntry))


decodeSourceFile : Decoder SourceFile
decodeSourceFile =
    JD.map2 SourceFile
        (JD.field "path" JD.string)
        (JD.field "content" JD.string)


decodeReplayEntry : Decoder ReplayEntry
decodeReplayEntry =
    JD.map2 ReplayEntry
        (JD.field "name" JD.string)
        (JD.field "certificate" decodeCertificate)


type alias Report =
    { status : Status
    , results : List Row
    , errors : List String
    , nonTotalFunctions : List String
    }


type alias Row =
    { moduleName : String
    , name : String
    , kind : String
    , goal : String
    , passed : Bool
    , specVerified : Bool
    , nodeCount : Int
    , specStepCount : Int
    , message : String
    , certificate : Maybe Certificate
    }


summarize : Bool -> Bool -> VerifyReport -> Report
summarize showSteps includeCerts report =
    let
        nonTotal =
            Dict.toList report.program.funcs
                |> List.filterMap
                    (\( k, f ) ->
                        if not f.isTotal then
                            Just k

                        else
                            Nothing
                    )
    in
    { status = status report
    , results = List.map (summarizeResult showSteps includeCerts) report.results
    , errors = report.errors
    , nonTotalFunctions = nonTotal
    }


summarizeResult : Bool -> Bool -> ProofResult -> Row
summarizeResult showSteps includeCerts result =
    let
        kindName kind =
            case kind of
                TheoremProof ->
                    "theorem"

                Measure ->
                    "measure"

                Contract ->
                    "requires"

        row source kind goal passed steps message certificate =
            { moduleName = source.moduleName
            , name = source.name
            , kind = kind
            , goal = goal
            , passed = passed
            , specVerified = steps > 0

            -- fallback-ok: A result without evidence has no certificate nodes.
            , nodeCount = Maybe.map (.nodes >> List.length) certificate |> Maybe.withDefault 0
            , specStepCount = steps
            , message = message
            , certificate =
                if includeCerts then
                    certificate

                else
                    Nothing
            }
    in
    case result of
        Rejected source kind goal message ->
            row source (kindName kind) goal False 0 message Nothing

        Registered source description ->
            row source "registration" description True 0 "Registered without proof obligations" Nothing

        Verified proof ->
            let
                evidence =
                    details proof

                steps =
                    if showSteps || evidence.kind == Measure then
                        evidence.specStepCount

                    else
                        0

                message =
                    if steps > 0 then
                        "Verified by Check.accept + Spec.replaySteps"

                    else
                        "Verified by Check.accept"
            in
            row evidence.source (kindName evidence.kind) (Spec.formulaToString evidence.certificate.goal) True steps message (Just evidence.certificate)


encodeReport : Targets Report -> JE.Value
encodeReport reports =
    let
        encodeRow row =
            JE.object
                ([ ( "moduleName", JE.string row.moduleName )
                 , ( "name", JE.string row.name )
                 , ( "kind", JE.string row.kind )
                 , ( "goal", JE.string row.goal )
                 , ( "passed", JE.bool row.passed )
                 , ( "specVerified", JE.bool row.specVerified )
                 , ( "nodeCount", JE.int row.nodeCount )
                 , ( "specStepCount", JE.int row.specStepCount )
                 , ( "message", JE.string row.message )
                 ]
                    ++ (case row.certificate of
                            Just cert ->
                                [ ( "certificate", encodeCertificate cert ) ]

                            Nothing ->
                                []
                       )
                )

        one target report =
            JE.object
                [ ( "ok", JE.bool (report.status == Proved) )
                , ( "target", JE.string (Num.name target) )
                , ( "interpretation", JE.string (Num.identityOf target) )
                , ( "status"
                  , JE.string
                        (case report.status of
                            Proved ->
                                "verified"

                            RegisteredOnly ->
                                "registered"

                            Unproved ->
                                "unproved"

                            Invalid ->
                                "error"
                        )
                  )
                , ( "results", JE.list encodeRow report.results )
                , ( "errors", JE.list JE.string report.errors )
                , ( "nonTotalFunctions", JE.list JE.string report.nonTotalFunctions )
                ]
    in
    case reports of
        Single target report ->
            one target report

        Both js native ->
            JE.object
                [ ( "ok", JE.bool (js.status == Proved && native.status == Proved) )
                , ( "target", JE.string "all" )
                , ( "targets", JE.list identity (Targets.items (Targets.map one reports)) )
                ]


encodeBundle : List SourceFile -> Targets Report -> Result String String
encodeBundle files reports =
    let
        source file =
            JE.object [ ( "path", JE.string file.path ), ( "content", JE.string file.content ) ]

        entry row =
            Maybe.map (\cert -> JE.object [ ( "name", JE.string (row.moduleName ++ "." ++ row.name) ), ( "certificate", encodeCertificate cert ) ]) row.certificate

        trace _ report =
            let
                proofs =
                    List.filter (\row -> row.kind /= "registration") report.results

                entries =
                    List.filterMap entry proofs
            in
            if report.status /= Proved || List.length entries /= List.length proofs then
                Err "Incomplete certificate export"

            else if List.isEmpty proofs then
                Err "No proof certificates to export"

            else
                Ok (JE.list identity entries)

        recorded target entries =
            JE.object [ ( "target", JE.string (Num.name target) ), ( "certificates", entries ) ]

        bundle sets =
            case sets of
                Single Num.Exact entries ->
                    JE.object [ ( "files", JE.list source files ), ( "certificates", entries ) ]

                -- fallback-ok: Runtime bundles have versioned, independent traces.
                _ ->
                    JE.object
                        [ ( "files", JE.list source files )
                        , ( "interpretation", JE.string (Targets.version sets) )
                        , ( "targets", JE.list identity (Targets.items (Targets.map recorded sets)) )
                        ]
    in
    Targets.map trace reports |> Targets.sequence |> Result.map (bundle >> JE.encode 0 >> (\s -> s ++ "\n"))



-- CERTIFICATE / FORMULA / EXPR JSON CODECS


encodeCertificate : Certificate -> JE.Value
encodeCertificate cert =
    JE.object
        [ ( "goal", encodeFormula cert.goal )
        , ( "nodes", JE.list encodeCertNode cert.nodes )
        ]


decodeCertificate : Decoder Certificate
decodeCertificate =
    JD.map2 Certificate
        (JD.field "goal" decodeFormula)
        (JD.field "nodes" (JD.list decodeCertNode))


encodeCertNode : CertNode -> JE.Value
encodeCertNode node =
    case node of
        NTrueIntro ->
            JE.object [ ( "tag", JE.string "NTrueIntro" ) ]

        NAssume p ->
            JE.object [ ( "tag", JE.string "NAssume" ), ( "p", encodeFormula p ) ]

        NDischarge p i ->
            JE.object [ ( "tag", JE.string "NDischarge" ), ( "p", encodeFormula p ), ( "i", JE.int i ) ]

        NModusPonens i j ->
            JE.object [ ( "tag", JE.string "NModusPonens" ), ( "i", JE.int i ), ( "j", JE.int j ) ]

        NAndIntro i j ->
            JE.object [ ( "tag", JE.string "NAndIntro" ), ( "i", JE.int i ), ( "j", JE.int j ) ]

        NAndLeft i ->
            JE.object [ ( "tag", JE.string "NAndLeft" ), ( "i", JE.int i ) ]

        NAndRight i ->
            JE.object [ ( "tag", JE.string "NAndRight" ), ( "i", JE.int i ) ]

        NOrLeft q i ->
            JE.object [ ( "tag", JE.string "NOrLeft" ), ( "q", encodeFormula q ), ( "i", JE.int i ) ]

        NOrRight p i ->
            JE.object [ ( "tag", JE.string "NOrRight" ), ( "p", encodeFormula p ), ( "i", JE.int i ) ]

        NOrElim i j k ->
            JE.object [ ( "tag", JE.string "NOrElim" ), ( "i", JE.int i ), ( "j", JE.int j ), ( "k", JE.int k ) ]

        NNotIntro p i ->
            JE.object [ ( "tag", JE.string "NNotIntro" ), ( "p", encodeFormula p ), ( "i", JE.int i ) ]

        NNotElim i j ->
            JE.object [ ( "tag", JE.string "NNotElim" ), ( "i", JE.int i ), ( "j", JE.int j ) ]

        NExFalso q i ->
            JE.object [ ( "tag", JE.string "NExFalso" ), ( "q", encodeFormula q ), ( "i", JE.int i ) ]

        NRefl e ->
            JE.object [ ( "tag", JE.string "NRefl" ), ( "e", encodeExpr e ) ]

        NSym i ->
            JE.object [ ( "tag", JE.string "NSym" ), ( "i", JE.int i ) ]

        NTrans i j ->
            JE.object [ ( "tag", JE.string "NTrans" ), ( "i", JE.int i ), ( "j", JE.int j ) ]

        NCompute fl fr l r ->
            JE.object
                [ ( "tag", JE.string "NCompute" )
                , ( "fl", JE.int fl )
                , ( "fr", JE.int fr )
                , ( "l", encodeExpr l )
                , ( "r", encodeExpr r )
                ]

        NStepTotal e ->
            JE.object [ ( "tag", JE.string "NStepTotal" ), ( "e", encodeExpr e ) ]

        NDelta e ->
            JE.object [ ( "tag", JE.string "NDelta" ), ( "e", encodeExpr e ) ]

        NStepRaw e ->
            JE.object [ ( "tag", JE.string "NStepRaw" ), ( "e", encodeExpr e ) ]

        NEvalRefl e ->
            JE.object [ ( "tag", JE.string "NEvalRefl" ), ( "e", encodeExpr e ) ]

        NEvalTrans i j ->
            JE.object [ ( "tag", JE.string "NEvalTrans" ), ( "i", JE.int i ), ( "j", JE.int j ) ]

        NFinish i ->
            JE.object [ ( "tag", JE.string "NFinish" ), ( "i", JE.int i ) ]

        NSubst v t i j ->
            JE.object
                [ ( "tag", JE.string "NSubst" )
                , ( "v", JE.string v )
                , ( "t", encodeFormula t )
                , ( "i", JE.int i )
                , ( "j", JE.int j )
                ]

        NCtorDisj i ->
            JE.object [ ( "tag", JE.string "NCtorDisj" ), ( "i", JE.int i ) ]

        NCtorInj f i ->
            JE.object [ ( "tag", JE.string "NCtorInj" ), ( "f", JE.int f ), ( "i", JE.int i ) ]

        NForAllIntro x i ->
            JE.object [ ( "tag", JE.string "NForAllIntro" ), ( "x", encodeBinder x ), ( "i", JE.int i ) ]

        NForAllElim e i ->
            JE.object [ ( "tag", JE.string "NForAllElim" ), ( "e", encodeExpr e ), ( "i", JE.int i ) ]

        NExistsIntro e x b i ->
            JE.object
                [ ( "tag", JE.string "NExistsIntro" )
                , ( "e", encodeExpr e )
                , ( "x", encodeBinder x )
                , ( "b", encodeFormula b )
                , ( "i", JE.int i )
                ]

        NInduct tn vn b cv idxs ->
            JE.object
                [ ( "tag", JE.string "NInduct" )
                , ( "tn", JE.string tn )
                , ( "vn", encodeBinder vn )
                , ( "b", encodeFormula b )
                , ( "cv", JE.list (\( c, vs ) -> JE.object [ ( "c", JE.string c ), ( "vs", JE.list JE.string vs ) ]) cv )
                , ( "idxs", JE.list JE.int idxs )
                ]

        NNatInduct vn b i j ->
            JE.object
                [ ( "tag", JE.string "NNatInduct" )
                , ( "vn", JE.string vn )
                , ( "b", encodeFormula b )
                , ( "i", JE.int i )
                , ( "j", JE.int j )
                ]

        NBoolCases e i j ->
            JE.object
                [ ( "tag", JE.string "NBoolCases" )
                , ( "e", encodeExpr e )
                , ( "i", JE.int i )
                , ( "j", JE.int j )
                ]

        NIntAxiom ax ->
            JE.object [ ( "tag", JE.string "NIntAxiom" ), ( "ax", encodeIntAxiom ax ) ]


decodeCertNode : Decoder CertNode
decodeCertNode =
    JD.field "tag" JD.string
        |> JD.andThen
            (\tag ->
                case tag of
                    "NTrueIntro" ->
                        JD.succeed NTrueIntro

                    "NAssume" ->
                        JD.map NAssume (JD.field "p" decodeFormula)

                    "NDischarge" ->
                        JD.map2 NDischarge (JD.field "p" decodeFormula) (JD.field "i" safeInt)

                    "NModusPonens" ->
                        JD.map2 NModusPonens (JD.field "i" safeInt) (JD.field "j" safeInt)

                    "NAndIntro" ->
                        JD.map2 NAndIntro (JD.field "i" safeInt) (JD.field "j" safeInt)

                    "NAndLeft" ->
                        JD.map NAndLeft (JD.field "i" safeInt)

                    "NAndRight" ->
                        JD.map NAndRight (JD.field "i" safeInt)

                    "NOrLeft" ->
                        JD.map2 NOrLeft (JD.field "q" decodeFormula) (JD.field "i" safeInt)

                    "NOrRight" ->
                        JD.map2 NOrRight (JD.field "p" decodeFormula) (JD.field "i" safeInt)

                    "NOrElim" ->
                        JD.map3 NOrElim (JD.field "i" safeInt) (JD.field "j" safeInt) (JD.field "k" safeInt)

                    "NNotIntro" ->
                        JD.map2 NNotIntro (JD.field "p" decodeFormula) (JD.field "i" safeInt)

                    "NNotElim" ->
                        JD.map2 NNotElim (JD.field "i" safeInt) (JD.field "j" safeInt)

                    "NExFalso" ->
                        JD.map2 NExFalso (JD.field "q" decodeFormula) (JD.field "i" safeInt)

                    "NRefl" ->
                        JD.map NRefl (JD.field "e" decodeExpr)

                    "NSym" ->
                        JD.map NSym (JD.field "i" safeInt)

                    "NTrans" ->
                        JD.map2 NTrans (JD.field "i" safeInt) (JD.field "j" safeInt)

                    "NCompute" ->
                        JD.map4 NCompute
                            (JD.field "fl" fuel)
                            (JD.field "fr" fuel)
                            (JD.field "l" decodeExpr)
                            (JD.field "r" decodeExpr)

                    "NStepTotal" ->
                        JD.map NStepTotal (JD.field "e" decodeExpr)

                    "NDelta" ->
                        JD.map NDelta (JD.field "e" decodeExpr)

                    "NStepRaw" ->
                        JD.map NStepRaw (JD.field "e" decodeExpr)

                    "NEvalRefl" ->
                        JD.map NEvalRefl (JD.field "e" decodeExpr)

                    "NEvalTrans" ->
                        JD.map2 NEvalTrans (JD.field "i" safeInt) (JD.field "j" safeInt)

                    "NFinish" ->
                        JD.map NFinish (JD.field "i" safeInt)

                    "NSubst" ->
                        JD.map4 NSubst
                            (JD.field "v" JD.string)
                            (JD.field "t" decodeFormula)
                            (JD.field "i" safeInt)
                            (JD.field "j" safeInt)

                    "NCtorDisj" ->
                        JD.map NCtorDisj (JD.field "i" safeInt)

                    "NCtorInj" ->
                        JD.map2 NCtorInj (JD.field "f" safeInt) (JD.field "i" safeInt)

                    "NForAllIntro" ->
                        JD.map2 NForAllIntro (JD.field "x" decodeBinder) (JD.field "i" safeInt)

                    "NForAllElim" ->
                        JD.map2 NForAllElim (JD.field "e" decodeExpr) (JD.field "i" safeInt)

                    "NExistsIntro" ->
                        JD.map4 NExistsIntro
                            (JD.field "e" decodeExpr)
                            (JD.field "x" decodeBinder)
                            (JD.field "b" decodeFormula)
                            (JD.field "i" safeInt)

                    "NInduct" ->
                        JD.map5 NInduct
                            (JD.field "tn" JD.string)
                            (JD.field "vn" decodeBinder)
                            (JD.field "b" decodeFormula)
                            (JD.field "cv" (JD.list (JD.map2 Tuple.pair (JD.field "c" JD.string) (JD.field "vs" (JD.list JD.string)))))
                            (JD.field "idxs" (JD.list safeInt))

                    "NNatInduct" ->
                        JD.map4 NNatInduct
                            (JD.field "vn" JD.string)
                            (JD.field "b" decodeFormula)
                            (JD.field "i" safeInt)
                            (JD.field "j" safeInt)

                    "NBoolCases" ->
                        JD.map3 NBoolCases
                            (JD.field "e" decodeExpr)
                            (JD.field "i" safeInt)
                            (JD.field "j" safeInt)

                    "NIntAxiom" ->
                        JD.map NIntAxiom (JD.field "ax" decodeIntAxiom)

                    other ->
                        JD.fail ("Unknown CertNode tag: " ++ other)
            )


encodeBinder : Binder -> JE.Value
encodeBinder binder =
    JE.object [ ( "name", JE.string binder.name ), ( "sort", encodeSort binder.sort ) ]


decodeBinder : Decoder Binder
decodeBinder =
    JD.map2 Binder (JD.field "name" JD.string) (JD.field "sort" decodeSort)


encodeSort : Sort -> JE.Value
encodeSort sort =
    case sort of
        Generic x ->
            JE.object [ ( "var", JE.string x ) ]

        Restricted req x ->
            JE.object [ ( "require", JE.string (Elm.requirementName req) ), ( "variable", JE.string x ) ]

        Rigid _ _ ->
            JE.null

        Named n args ->
            JE.object [ ( "name", JE.string n ), ( "args", JE.list encodeSort args ) ]

        Fields open fs ->
            -- fallback-ok: A closed row is encoded as JSON null.
            JE.object [ ( "row", Maybe.map JE.string open |> Maybe.withDefault JE.null ), ( "fields", JE.list (\( k, t ) -> JE.object [ ( "k", JE.string k ), ( "sort", encodeSort t ) ]) fs ) ]


decodeRequirement : Decoder Elm.Requirement
decodeRequirement =
    JD.string
        |> JD.andThen
            (\name ->
                [ Elm.Numeric, Elm.Ordered, Elm.Equality, Elm.Appendable, Elm.OrderedAppend, Elm.EqualityAppend ]
                    |> List.filter (\r -> Elm.requirementName r == name)
                    |> List.head
                    |> Maybe.map JD.succeed
                    -- fallback-ok: An unknown type constraint is a decoding error.
                    |> Maybe.withDefault (JD.fail "Invalid type constraint")
            )


decodeSort : Decoder Sort
decodeSort =
    Input.recursive
        (\child ->
            JD.oneOf
                [ JD.map Generic (JD.field "var" JD.string)
                , JD.map2 Restricted (JD.field "require" decodeRequirement) (JD.field "variable" JD.string)
                , JD.map2 Named (JD.field "name" JD.string) (JD.field "args" (JD.list child))
                , JD.map2 Fields
                    (JD.field "row" (JD.nullable JD.string))
                    (JD.field "fields" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "sort" child))))
                ]
        )


encodeFormula : Formula -> JE.Value
encodeFormula formula =
    case formula of
        FTrue ->
            JE.object [ ( "tag", JE.string "FTrue" ) ]

        FFalse ->
            JE.object [ ( "tag", JE.string "FFalse" ) ]

        FEq a b ->
            JE.object [ ( "tag", JE.string "FEq" ), ( "a", encodeExpr a ), ( "b", encodeExpr b ) ]

        FReach a b ->
            JE.object [ ( "tag", JE.string "FReach" ), ( "a", encodeExpr a ), ( "b", encodeExpr b ) ]

        FEval a b ->
            JE.object [ ( "tag", JE.string "FEval" ), ( "a", encodeExpr a ), ( "b", encodeExpr b ) ]

        FNot p ->
            JE.object [ ( "tag", JE.string "FNot" ), ( "p", encodeFormula p ) ]

        FAnd p q ->
            JE.object [ ( "tag", JE.string "FAnd" ), ( "p", encodeFormula p ), ( "q", encodeFormula q ) ]

        FOr p q ->
            JE.object [ ( "tag", JE.string "FOr" ), ( "p", encodeFormula p ), ( "q", encodeFormula q ) ]

        FImplies p q ->
            JE.object [ ( "tag", JE.string "FImplies" ), ( "p", encodeFormula p ), ( "q", encodeFormula q ) ]

        FForAll x p ->
            JE.object [ ( "tag", JE.string "FForAll" ), ( "x", encodeBinder x ), ( "p", encodeFormula p ) ]

        FExists x p ->
            JE.object [ ( "tag", JE.string "FExists" ), ( "x", encodeBinder x ), ( "p", encodeFormula p ) ]


decodeFormula : Decoder Formula
decodeFormula =
    Input.recursive
        (\child ->
            JD.field "tag" JD.string
                |> JD.andThen
                    (\tag ->
                        case tag of
                            "FTrue" ->
                                JD.succeed FTrue

                            "FFalse" ->
                                JD.succeed FFalse

                            "FEq" ->
                                JD.map2 FEq (JD.field "a" decodeExpr) (JD.field "b" decodeExpr)

                            "FReach" ->
                                JD.fail "Raw reachability cannot be supplied as a proposition"

                            "FEval" ->
                                JD.map2 FEval (JD.field "a" decodeExpr) (JD.field "b" decodeExpr)

                            "FNot" ->
                                JD.map FNot (JD.field "p" child)

                            "FAnd" ->
                                JD.map2 FAnd (JD.field "p" child) (JD.field "q" child)

                            "FOr" ->
                                JD.map2 FOr (JD.field "p" child) (JD.field "q" child)

                            "FImplies" ->
                                JD.map2 FImplies (JD.field "p" child) (JD.field "q" child)

                            "FForAll" ->
                                JD.map2 FForAll (JD.field "x" decodeBinder) (JD.field "p" child)

                            "FExists" ->
                                JD.map2 FExists (JD.field "x" decodeBinder) (JD.field "p" child)

                            other ->
                                JD.fail ("Unknown Formula tag: " ++ other)
                    )
        )


encodeIntAxiom : IntAxiom -> JE.Value
encodeIntAxiom ax =
    case ax of
        AxAddZeroRight x ->
            JE.object [ ( "tag", JE.string "AxAddZeroRight" ), ( "x", encodeExpr x ) ]

        AxAddZeroLeft x ->
            JE.object [ ( "tag", JE.string "AxAddZeroLeft" ), ( "x", encodeExpr x ) ]

        AxAddComm x y ->
            JE.object [ ( "tag", JE.string "AxAddComm" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxAddAssoc x y z ->
            JE.object [ ( "tag", JE.string "AxAddAssoc" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ), ( "z", encodeExpr z ) ]

        AxSubSelf x ->
            JE.object [ ( "tag", JE.string "AxSubSelf" ), ( "x", encodeExpr x ) ]

        AxSubAdd x y ->
            JE.object [ ( "tag", JE.string "AxSubAdd" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxAddSub x y ->
            JE.object [ ( "tag", JE.string "AxAddSub" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxLeRefl x ->
            JE.object [ ( "tag", JE.string "AxLeRefl" ), ( "x", encodeExpr x ) ]

        AxLeTrans x y z ->
            JE.object [ ( "tag", JE.string "AxLeTrans" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ), ( "z", encodeExpr z ) ]

        AxLeAntisym x y ->
            JE.object [ ( "tag", JE.string "AxLeAntisym" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxLeAddMono x y c ->
            JE.object [ ( "tag", JE.string "AxLeAddMono" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ), ( "c", encodeExpr c ) ]

        AxLeAddCancel x y c ->
            JE.object [ ( "tag", JE.string "AxLeAddCancel" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ), ( "c", encodeExpr c ) ]

        AxLtToLeSucc x y ->
            JE.object [ ( "tag", JE.string "AxLtToLeSucc" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxLeSuccToLt x y ->
            JE.object [ ( "tag", JE.string "AxLeSuccToLt" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxLtToLe x y ->
            JE.object [ ( "tag", JE.string "AxLtToLe" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxNotLeToGt x y ->
            JE.object [ ( "tag", JE.string "AxNotLeToGt" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxNotLtToLe x y ->
            JE.object [ ( "tag", JE.string "AxNotLtToLe" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxGtToLt x y ->
            JE.object [ ( "tag", JE.string "AxGtToLt" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxGeToLe x y ->
            JE.object [ ( "tag", JE.string "AxGeToLe" ), ( "x", encodeExpr x ), ( "y", encodeExpr y ) ]

        AxEqBoolTrue a b ->
            JE.object [ ( "tag", JE.string "AxEqBoolTrue" ), ( "a", encodeExpr a ), ( "b", encodeExpr b ) ]

        AxEqBoolFalse a b ->
            JE.object [ ( "tag", JE.string "AxEqBoolFalse" ), ( "a", encodeExpr a ), ( "b", encodeExpr b ) ]

        AxEqBoolRefl a ->
            JE.object [ ( "tag", JE.string "AxEqBoolRefl" ), ( "a", encodeExpr a ) ]

        AxNotBool b ->
            JE.object [ ( "tag", JE.string "AxNotBool" ), ( "b", encodeExpr b ) ]


decodeIntAxiom : Decoder IntAxiom
decodeIntAxiom =
    JD.field "tag" JD.string
        |> JD.andThen
            (\tag ->
                case tag of
                    "AxAddZeroRight" ->
                        JD.map AxAddZeroRight (JD.field "x" decodeExpr)

                    "AxAddZeroLeft" ->
                        JD.map AxAddZeroLeft (JD.field "x" decodeExpr)

                    "AxAddComm" ->
                        JD.map2 AxAddComm (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxAddAssoc" ->
                        JD.map3 AxAddAssoc (JD.field "x" decodeExpr) (JD.field "y" decodeExpr) (JD.field "z" decodeExpr)

                    "AxSubSelf" ->
                        JD.map AxSubSelf (JD.field "x" decodeExpr)

                    "AxSubAdd" ->
                        JD.map2 AxSubAdd (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxAddSub" ->
                        JD.map2 AxAddSub (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxLeRefl" ->
                        JD.map AxLeRefl (JD.field "x" decodeExpr)

                    "AxLeTrans" ->
                        JD.map3 AxLeTrans (JD.field "x" decodeExpr) (JD.field "y" decodeExpr) (JD.field "z" decodeExpr)

                    "AxLeAntisym" ->
                        JD.map2 AxLeAntisym (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxLeAddMono" ->
                        JD.map3 AxLeAddMono (JD.field "x" decodeExpr) (JD.field "y" decodeExpr) (JD.field "c" decodeExpr)

                    "AxLeAddCancel" ->
                        JD.map3 AxLeAddCancel (JD.field "x" decodeExpr) (JD.field "y" decodeExpr) (JD.field "c" decodeExpr)

                    "AxLtToLeSucc" ->
                        JD.map2 AxLtToLeSucc (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxLeSuccToLt" ->
                        JD.map2 AxLeSuccToLt (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxLtToLe" ->
                        JD.map2 AxLtToLe (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxNotLeToGt" ->
                        JD.map2 AxNotLeToGt (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxNotLtToLe" ->
                        JD.map2 AxNotLtToLe (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxGtToLt" ->
                        JD.map2 AxGtToLt (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxGeToLe" ->
                        JD.map2 AxGeToLe (JD.field "x" decodeExpr) (JD.field "y" decodeExpr)

                    "AxEqBoolTrue" ->
                        JD.map2 AxEqBoolTrue (JD.field "a" decodeExpr) (JD.field "b" decodeExpr)

                    "AxEqBoolFalse" ->
                        JD.map2 AxEqBoolFalse (JD.field "a" decodeExpr) (JD.field "b" decodeExpr)

                    "AxEqBoolRefl" ->
                        JD.map AxEqBoolRefl (JD.field "a" decodeExpr)

                    "AxNotBool" ->
                        JD.map AxNotBool (JD.field "b" decodeExpr)

                    other ->
                        JD.fail ("Unknown IntAxiom tag: " ++ other)
            )


encodeExpr : Expr -> JE.Value
encodeExpr expr =
    case expr of
        EGlobal name ->
            JE.object [ ( "tag", JE.string "EGlobal" ), ( "x", JE.string name ) ]

        EVar x ->
            JE.object [ ( "tag", JE.string "EVar" ), ( "x", JE.string x ) ]

        EInt n ->
            JE.object [ ( "tag", JE.string "EInt" ), ( "n", JE.int n ) ]

        EWide n ->
            JE.object [ ( "tag", JE.string "EWide" ), ( "n", JE.string (I.toString n) ) ]

        EBool b ->
            JE.object [ ( "tag", JE.string "EBool" ), ( "b", JE.bool b ) ]

        EString s ->
            JE.object [ ( "tag", JE.string "EString" ), ( "s", JE.string s ) ]

        EChar c ->
            JE.object [ ( "tag", JE.string "EChar" ), ( "c", JE.string (String.fromChar c) ) ]

        EUnit ->
            JE.object [ ( "tag", JE.string "EUnit" ) ]

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    Elm.listSpine expr
            in
            JE.object [ ( "tag", JE.string "EList" ), ( "items", JE.list encodeExpr items ), ( "tail", encodeExpr tail ) ]

        ECtor c args ->
            JE.object [ ( "tag", JE.string "ECtor" ), ( "c", JE.string c ), ( "args", JE.list encodeExpr args ) ]

        ERecord fs ->
            JE.object [ ( "tag", JE.string "ERecord" ), ( "fs", JE.list (\( k, v ) -> JE.object [ ( "k", JE.string k ), ( "v", encodeExpr v ) ]) fs ) ]

        EAccess r f ->
            JE.object [ ( "tag", JE.string "EAccess" ), ( "r", encodeExpr r ), ( "f", JE.string f ) ]

        EUpdate r fs ->
            JE.object [ ( "tag", JE.string "EUpdate" ), ( "r", encodeExpr r ), ( "fs", JE.list (\( k, v ) -> JE.object [ ( "k", JE.string k ), ( "v", encodeExpr v ) ]) fs ) ]

        ELam x b ->
            JE.object [ ( "tag", JE.string "ELam" ), ( "x", JE.string x ), ( "b", encodeExpr b ) ]

        EApp f a ->
            JE.object [ ( "tag", JE.string "EApp" ), ( "f", encodeExpr f ), ( "a", encodeExpr a ) ]

        ELet x signature rhs b ->
            -- fallback-ok: An unannotated let has an explicit null signature.
            JE.object [ ( "tag", JE.string "ELet" ), ( "x", JE.string x ), ( "signature", Maybe.map encodeSort signature |> Maybe.withDefault JE.null ), ( "rhs", encodeExpr rhs ), ( "b", encodeExpr b ) ]

        EIf c t f ->
            JE.object [ ( "tag", JE.string "EIf" ), ( "c", encodeExpr c ), ( "t", encodeExpr t ), ( "f", encodeExpr f ) ]

        ECase s arms ->
            JE.object
                [ ( "tag", JE.string "ECase" )
                , ( "s", encodeExpr s )
                , ( "arms", JE.list (\( p, b ) -> JE.object [ ( "p", encodePattern p ), ( "b", encodeExpr b ) ]) arms )
                ]

        EPrim op args ->
            JE.object [ ( "tag", JE.string "EPrim" ), ( "op", JE.string (Elm.primName op) ), ( "args", JE.list encodeExpr args ) ]


decodeExpr : Decoder Expr
decodeExpr =
    Input.recursive
        (\child ->
            JD.field "tag" JD.string
                |> JD.andThen
                    (\tag ->
                        case tag of
                            "EGlobal" ->
                                JD.map EGlobal (JD.field "x" JD.string)

                            "EList" ->
                                JD.map2 Elm.listFrom (JD.field "items" (JD.list child)) (JD.field "tail" child)

                            "EVar" ->
                                JD.map EVar (JD.field "x" JD.string)

                            "EInt" ->
                                JD.map EInt (JD.field "n" safeInt)

                            "EWide" ->
                                JD.field "n" wideInt

                            "EBool" ->
                                JD.map EBool (JD.field "b" JD.bool)

                            "EString" ->
                                JD.map EString (JD.field "s" scalarString)

                            "EChar" ->
                                JD.map EChar (JD.field "c" scalar)

                            "EUnit" ->
                                JD.succeed EUnit

                            "ECtor" ->
                                JD.map2 ECtor (JD.field "c" JD.string) (JD.field "args" (JD.list child))

                            "ERecord" ->
                                JD.map ERecord (JD.field "fs" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "v" child))))

                            "EAccess" ->
                                JD.map2 EAccess (JD.field "r" child) (JD.field "f" JD.string)

                            "EUpdate" ->
                                JD.map2 EUpdate
                                    (JD.field "r" child)
                                    (JD.field "fs" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "v" child))))

                            "ELam" ->
                                JD.map2 ELam (JD.field "x" JD.string) (JD.field "b" child)

                            "EApp" ->
                                JD.map2 EApp (JD.field "f" child) (JD.field "a" child)

                            "ELet" ->
                                JD.map4 ELet (JD.field "x" JD.string) (JD.field "signature" (JD.nullable decodeSort)) (JD.field "rhs" child) (JD.field "b" child)

                            "EIf" ->
                                JD.map3 EIf (JD.field "c" child) (JD.field "t" child) (JD.field "f" child)

                            "ECase" ->
                                JD.map2 ECase
                                    (JD.field "s" child)
                                    (JD.field "arms" (JD.list (JD.map2 Tuple.pair (JD.field "p" decodePattern) (JD.field "b" child))))

                            "EPrim" ->
                                JD.map2 EPrim
                                    (JD.field "op" decodePrimOp)
                                    (JD.field "args" (JD.list child))

                            other ->
                                JD.fail ("Unknown Expr tag: " ++ other)
                    )
        )


encodePattern : Pattern -> JE.Value
encodePattern pat =
    case pat of
        PWild ->
            JE.object [ ( "tag", JE.string "PWild" ) ]

        PVar x ->
            JE.object [ ( "tag", JE.string "PVar" ), ( "x", JE.string x ) ]

        PInt n ->
            JE.object [ ( "tag", JE.string "PInt" ), ( "n", JE.int n ) ]

        PBool b ->
            JE.object [ ( "tag", JE.string "PBool" ), ( "b", JE.bool b ) ]

        PString s ->
            JE.object [ ( "tag", JE.string "PString" ), ( "s", JE.string s ) ]

        PChar c ->
            JE.object [ ( "tag", JE.string "PChar" ), ( "c", JE.string (String.fromChar c) ) ]

        PUnit ->
            JE.object [ ( "tag", JE.string "PUnit" ) ]

        PCtor c ps ->
            JE.object [ ( "tag", JE.string "PCtor" ), ( "c", JE.string c ), ( "ps", JE.list encodePattern ps ) ]

        PRecord fields ->
            JE.object [ ( "tag", JE.string "PRecord" ), ( "fields", JE.list (\( k, x ) -> JE.object [ ( "k", JE.string k ), ( "x", JE.string x ) ]) fields ) ]

        PAs inner x ->
            JE.object [ ( "tag", JE.string "PAs" ), ( "inner", encodePattern inner ), ( "x", JE.string x ) ]


decodePattern : Decoder Pattern
decodePattern =
    Input.recursive
        (\child ->
            JD.field "tag" JD.string
                |> JD.andThen
                    (\tag ->
                        case tag of
                            "PWild" ->
                                JD.succeed PWild

                            "PVar" ->
                                JD.map PVar (JD.field "x" JD.string)

                            "PInt" ->
                                JD.map PInt (JD.field "n" safeInt)

                            "PBool" ->
                                JD.map PBool (JD.field "b" JD.bool)

                            "PString" ->
                                JD.map PString (JD.field "s" scalarString)

                            "PChar" ->
                                JD.map PChar (JD.field "c" scalar)

                            "PUnit" ->
                                JD.succeed PUnit

                            "PCtor" ->
                                JD.map2 PCtor (JD.field "c" JD.string) (JD.field "ps" (JD.list child))

                            "PRecord" ->
                                JD.map PRecord (JD.field "fields" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "x" JD.string))))

                            "PAs" ->
                                JD.map2 PAs (JD.field "inner" child) (JD.field "x" JD.string)

                            other ->
                                JD.fail ("Unknown Pattern tag: " ++ other)
                    )
        )


decodePrimOp : Decoder PrimOp
decodePrimOp =
    JD.string
        |> JD.andThen
            (\s ->
                case s of
                    "PAdd" ->
                        JD.succeed PAdd

                    "PSub" ->
                        JD.succeed PSub

                    "PMul" ->
                        JD.succeed PMul

                    "PIntDiv" ->
                        JD.succeed PIntDiv

                    "PModBy" ->
                        JD.succeed PModBy

                    "PNeg" ->
                        JD.succeed PNeg

                    "PEq" ->
                        JD.succeed PEq

                    "PNeq" ->
                        JD.succeed PNeq

                    "PLt" ->
                        JD.succeed PLt

                    "PLe" ->
                        JD.succeed PLe

                    "PGt" ->
                        JD.succeed PGt

                    "PGe" ->
                        JD.succeed PGe

                    "PAnd" ->
                        JD.succeed PAnd

                    "POr" ->
                        JD.succeed POr

                    "PNot" ->
                        JD.succeed PNot

                    "PAppend" ->
                        JD.succeed PAppend

                    "PStrLen" ->
                        JD.succeed PStrLen

                    other ->
                        JD.fail ("Unknown PrimOp: " ++ other)
            )
