port module Probe exposing (main)

import Course.Engine as Engine exposing (Verdict(..))
import Json.Decode as Decode
import Json.Encode as Encode


port ask : (Decode.Value -> msg) -> Sub msg


port answer : Encode.Value -> Cmd msg


main : Program () () Decode.Value
main =
    Platform.worker
        { init = \_ -> ( (), Cmd.none )
        , update = \value _ -> ( (), value |> respond |> answer )
        , subscriptions = \_ -> ask identity
        }


respond : Decode.Value -> Encode.Value
respond value =
    case Decode.decodeValue request value of
        Err problem ->
            Encode.string (Decode.errorToString problem)

        Ok req ->
            let
                target =
                    case req.target of
                        "js" ->
                            Engine.JavaScript

                        "eco-native" ->
                            Engine.EcoNative

                        _ ->
                            Engine.Exact

                report =
                    Engine.run target req.files
            in
            Encode.object
                [ ( "errors", Encode.list Encode.string report.errors )
                , ( "unproven", Encode.list Encode.string report.unproven )
                , ( "rows", Encode.list (encodeRow target req) report.rows )
                , ( "borrowed", Encode.list (encodeBorrowed target req report.rows) report.rows )
                ]


{-| Every other proved row's nodes, relabelled with this row's goal: what do
the four checks say to a proof borrowed from another claim?
-}
encodeBorrowed : Engine.Target -> Request -> List Engine.Row -> Engine.Row -> Encode.Value
encodeBorrowed target req rows row =
    case row.verdict of
        Verified mine ->
            rows
                |> List.filterMap
                    (\other ->
                        case other.verdict of
                            Verified theirs ->
                                if other.name == row.name then
                                    Nothing

                                else
                                    Just
                                        ( row.name ++ " with the nodes of " ++ other.name
                                        , Engine.audit target req.files mine.goal { goal = mine.goal, nodes = theirs.certificate.nodes }
                                            |> encodeResult (\verdict -> Encode.string (Debug.toString verdict))
                                        )

                            _ ->
                                Nothing
                    )
                |> Encode.object

        _ ->
            Encode.object []


encodeRow : Engine.Target -> Request -> Engine.Row -> Encode.Value
encodeRow target req row =
    Encode.object
        [ ( "name", Encode.string row.name )
        , ( "goal", Encode.string row.goal )
        , ( "verdict"
          , case row.verdict of
                Verified evidence ->
                    Encode.object
                        [ ( "nodes", Encode.int (List.length evidence.certificate.nodes) )
                        , ( "accepts", Engine.accepts target req.files evidence.goal evidence.certificate |> encodeResult Encode.bool )
                        , ( "nodeViews"
                          , Engine.nodes evidence.certificate
                                |> Encode.list
                                    (\view ->
                                        Encode.object
                                            [ ( "rule", Encode.string view.rule )
                                            , ( "uses", Encode.list Encode.int view.uses )
                                            , ( "detail", Encode.string view.detail )
                                            ]
                                    )
                          )
                        , ( "attacks"
                          , [ ( "Honest", Engine.Honest ), ( "DropLastNode", Engine.DropLastNode ), ( "StarveFuel", Engine.StarveFuel ), ( "SwapGoal", Engine.SwapGoal ), ( "AssumeTheGoal", Engine.AssumeTheGoal ), ( "MisuseRule", Engine.MisuseRule ) ]
                                |> List.map
                                    (\( name, attack ) ->
                                        ( name
                                        , Engine.audit target req.files evidence.goal (Engine.tamper attack evidence.certificate)
                                            |> encodeResult (\verdict -> Encode.string (Debug.toString verdict))
                                        )
                                    )
                                |> Encode.object
                          )
                        , ( "trace"
                          , if req.trace then
                                Engine.trace target req.files evidence.certificate |> encodeResult (Encode.list encodeStep)

                            else
                                Encode.null
                          )
                        ]

                Unproved message ->
                    Encode.string message

                Registered ->
                    Encode.string "registered"
          )
        ]


encodeResult : (a -> Encode.Value) -> Result String a -> Encode.Value
encodeResult encode result =
    case result of
        Ok value ->
            encode value

        Err problem ->
            Encode.string ("ERROR: " ++ problem)


encodeStep : Engine.Step -> Encode.Value
encodeStep step =
    Encode.object
        [ ( "rule", Encode.string step.rule )
        , ( "premises", Encode.list Encode.int step.premises )
        , ( "assumptions", Encode.list Encode.string step.assumptions )
        , ( "conclusion", Encode.string step.conclusion )
        ]


type alias Request =
    { files : List Engine.File
    , target : String
    , trace : Bool
    }


request : Decode.Decoder Request
request =
    Decode.map3 Request
        (Decode.field "files" (Decode.list (Decode.map2 Engine.File (Decode.field "path" Decode.string) (Decode.field "content" Decode.string))))
        (Decode.field "target" Decode.string)
        (Decode.field "trace" Decode.bool)
