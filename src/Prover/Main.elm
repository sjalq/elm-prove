port module Prover.Main exposing
    ( decodeCertificate
    , encodeCertificate
    , main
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
import Prover.Prove as Prove exposing (ProofResult, SourceFile, VerifyReport)
import Prover.Spec exposing (Formula(..), IntAxiom(..))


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
    = CmdCheck { requireSpec : Bool, includeCertificates : Bool, files : List SourceFile }
    | CmdSelfCheck { includeCertificates : Bool, files : List SourceFile }
    | CmdReplay { requireSpec : Bool, files : List SourceFile, entries : List ReplayEntry }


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
                , ( "errors", JE.list JE.string [ "Invalid CLI request JSON: " ++ JD.errorToString err ] )
                ]

        Ok (CmdCheck req) ->
            let
                report =
                    Prove.verifyProject { requireSpec = req.requireSpec } req.files
            in
            encodeReport req.includeCertificates report

        Ok (CmdSelfCheck req) ->
            let
                report =
                    Prove.verifySelfCheck req.files
            in
            encodeReport req.includeCertificates report

        Ok (CmdReplay req) ->
            handleReplay req


handleReplay : { requireSpec : Bool, files : List SourceFile, entries : List ReplayEntry } -> JE.Value
handleReplay req =
    Prove.replayProject { requireSpec = req.requireSpec } req.files req.entries
        |> encodeReport False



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
                if Elm.isSafeInt i then
                    JD.succeed i

                else
                    JD.fail "Expected a safe integer"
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
                        let
                            code =
                                Char.toCode ch
                        in
                        if (code < 0xD800 || code > 0xDFFF) && String.fromChar (Char.fromCode code) == s then
                            JD.succeed ch

                        else
                            JD.fail "Invalid Unicode scalar"

                    _ ->
                        JD.fail "Expected one character"
            )


decodeCommand : Decoder Command
decodeCommand =
    JD.map3 (\cmd rs ic -> ( cmd, rs, ic ))
        (JD.field "command" JD.string)
        (optionalBool "requireSpec")
        (optionalBool "includeCertificates")
        |> JD.andThen
            (\( cmd, rs, ic ) ->
                let
                    files =
                        JD.field "files" (JD.list decodeSourceFile)
                in
                case cmd of
                    "check" ->
                        JD.map (\fs -> CmdCheck { requireSpec = rs, includeCertificates = ic, files = fs }) files

                    "self-check" ->
                        JD.map (\fs -> CmdSelfCheck { includeCertificates = ic, files = fs }) files

                    "replay" ->
                        JD.map2 (\fs es -> CmdReplay { requireSpec = rs, files = fs, entries = es })
                            files
                            (JD.field "certificates" (JD.list decodeReplayEntry))

                    other ->
                        JD.fail ("Unknown command: " ++ other)
            )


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


encodeReport : Bool -> VerifyReport -> JE.Value
encodeReport includeCerts report =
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
    JE.object
        [ ( "ok", JE.bool report.ok )
        , ( "results", JE.list (encodeResult includeCerts) report.results )
        , ( "errors", JE.list JE.string report.errors )
        , ( "nonTotalFunctions", JE.list JE.string nonTotal )
        ]


encodeResult : Bool -> ProofResult -> JE.Value
encodeResult includeCerts r =
    let
        base =
            [ ( "moduleName", JE.string r.moduleName )
            , ( "name", JE.string r.name )
            , ( "kind", JE.string r.kind )
            , ( "goal", JE.string r.goal )
            , ( "passed", JE.bool r.passed )
            , ( "specVerified", JE.bool r.specVerified )
            , ( "nodeCount", JE.int r.nodeCount )
            , ( "specStepCount", JE.int r.specStepCount )
            , ( "message", JE.string r.message )
            ]
    in
    if includeCerts then
        case r.certificate of
            Just cert ->
                JE.object (base ++ [ ( "certificate", encodeCertificate cert ) ])

            Nothing ->
                JE.object base

    else
        JE.object base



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
            JE.object [ ( "row", Maybe.map JE.string open |> Maybe.withDefault JE.null ), ( "fields", JE.list (\( k, t ) -> JE.object [ ( "k", JE.string k ), ( "sort", encodeSort t ) ]) fs ) ]


decodeRequirement : Decoder Elm.Requirement
decodeRequirement =
    JD.string
        |> JD.andThen
            (\name ->
                [ Elm.Ordered, Elm.Equality, Elm.Appendable, Elm.OrderedAppend, Elm.EqualityAppend ]
                    |> List.filter (\r -> Elm.requirementName r == name)
                    |> List.head
                    |> Maybe.map JD.succeed
                    |> Maybe.withDefault (JD.fail "Invalid type constraint")
            )


decodeSort : Decoder Sort
decodeSort =
    JD.lazy
        (\() ->
            JD.oneOf
                [ JD.map Generic (JD.field "var" JD.string)
                , JD.map2 Restricted (JD.field "require" decodeRequirement) (JD.field "variable" JD.string)
                , JD.map2 Named (JD.field "name" JD.string) (JD.field "args" (JD.list decodeSort))
                , JD.map2 Fields
                    (JD.field "row" (JD.nullable JD.string))
                    (JD.field "fields" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "sort" decodeSort))))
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
    JD.lazy
        (\() ->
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
                                JD.map FNot (JD.field "p" decodeFormula)

                            "FAnd" ->
                                JD.map2 FAnd (JD.field "p" decodeFormula) (JD.field "q" decodeFormula)

                            "FOr" ->
                                JD.map2 FOr (JD.field "p" decodeFormula) (JD.field "q" decodeFormula)

                            "FImplies" ->
                                JD.map2 FImplies (JD.field "p" decodeFormula) (JD.field "q" decodeFormula)

                            "FForAll" ->
                                JD.map2 FForAll (JD.field "x" decodeBinder) (JD.field "p" decodeFormula)

                            "FExists" ->
                                JD.map2 FExists (JD.field "x" decodeBinder) (JD.field "p" decodeFormula)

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
    JD.lazy
        (\() ->
            JD.field "tag" JD.string
                |> JD.andThen
                    (\tag ->
                        case tag of
                            "EGlobal" ->
                                JD.map EGlobal (JD.field "x" JD.string)

                            "EList" ->
                                JD.map2 Elm.listFrom (JD.field "items" (JD.list decodeExpr)) (JD.field "tail" decodeExpr)

                            "EVar" ->
                                JD.map EVar (JD.field "x" JD.string)

                            "EInt" ->
                                JD.map EInt (JD.field "n" safeInt)

                            "EBool" ->
                                JD.map EBool (JD.field "b" JD.bool)

                            "EString" ->
                                JD.map EString (JD.field "s" JD.string)

                            "EChar" ->
                                JD.map EChar (JD.field "c" scalar)

                            "EUnit" ->
                                JD.succeed EUnit

                            "ECtor" ->
                                JD.map2 ECtor (JD.field "c" JD.string) (JD.field "args" (JD.list decodeExpr))

                            "ERecord" ->
                                JD.map ERecord (JD.field "fs" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "v" decodeExpr))))

                            "EAccess" ->
                                JD.map2 EAccess (JD.field "r" decodeExpr) (JD.field "f" JD.string)

                            "EUpdate" ->
                                JD.map2 EUpdate
                                    (JD.field "r" decodeExpr)
                                    (JD.field "fs" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "v" decodeExpr))))

                            "ELam" ->
                                JD.map2 ELam (JD.field "x" JD.string) (JD.field "b" decodeExpr)

                            "EApp" ->
                                JD.map2 EApp (JD.field "f" decodeExpr) (JD.field "a" decodeExpr)

                            "ELet" ->
                                JD.map4 ELet (JD.field "x" JD.string) (JD.field "signature" (JD.nullable decodeSort)) (JD.field "rhs" decodeExpr) (JD.field "b" decodeExpr)

                            "EIf" ->
                                JD.map3 EIf (JD.field "c" decodeExpr) (JD.field "t" decodeExpr) (JD.field "f" decodeExpr)

                            "ECase" ->
                                JD.map2 ECase
                                    (JD.field "s" decodeExpr)
                                    (JD.field "arms" (JD.list (JD.map2 Tuple.pair (JD.field "p" decodePattern) (JD.field "b" decodeExpr))))

                            "EPrim" ->
                                JD.map2 EPrim
                                    (JD.field "op" decodePrimOp)
                                    (JD.field "args" (JD.list decodeExpr))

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
    JD.lazy
        (\() ->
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
                                JD.map PString (JD.field "s" JD.string)

                            "PChar" ->
                                JD.map PChar (JD.field "c" scalar)

                            "PUnit" ->
                                JD.succeed PUnit

                            "PCtor" ->
                                JD.map2 PCtor (JD.field "c" JD.string) (JD.field "ps" (JD.list decodePattern))

                            "PRecord" ->
                                JD.map PRecord (JD.field "fields" (JD.list (JD.map2 Tuple.pair (JD.field "k" JD.string) (JD.field "x" JD.string))))

                            "PAs" ->
                                JD.map2 PAs (JD.field "inner" decodePattern) (JD.field "x" JD.string)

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
