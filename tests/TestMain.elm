port module TestMain exposing (main)

import Json.Encode as JE
import ProverTest
import Random
import Test.Runner exposing (SeededRunners(..))


port done : JE.Value -> Cmd msg


main : Program Int () ()
main =
    Platform.worker
        { init =
            \seedInt ->
                ( (), done (runAll seedInt) )
        , update = \_ m -> ( m, Cmd.none )
        , subscriptions = \_ -> Sub.none
        }


runAll : Int -> JE.Value
runAll seedInt =
    case Test.Runner.fromTest 100 (Random.initialSeed seedInt) ProverTest.suite of
        Invalid reason ->
            JE.object
                [ ( "ok", JE.bool False )
                , ( "results", JE.list identity [] )
                , ( "error", JE.string reason )
                ]

        Plain runners ->
            runRunners runners

        Only runners ->
            runRunners runners

        Skipping runners ->
            runRunners runners


runRunners : List Test.Runner.Runner -> JE.Value
runRunners runners =
    let
        evalOne r =
            let
                exps =
                    r.run ()

                failures =
                    List.filterMap Test.Runner.getFailureReason exps

                label =
                    String.join " > " (List.reverse r.labels)
            in
            { label = label
            , passed = List.isEmpty failures
            , failure =
                failures
                    |> List.head
                    |> Maybe.map (\f -> f.description)
                    |> Maybe.withDefault ""
            }

        results =
            List.map evalOne runners

        allOk =
            not (List.isEmpty results) && List.all .passed results
    in
    JE.object
        [ ( "ok", JE.bool allOk )
        , ( "results"
          , JE.list
                (\r ->
                    JE.object
                        [ ( "label", JE.string r.label )
                        , ( "passed", JE.bool r.passed )
                        , ( "failure", JE.string r.failure )
                        ]
                )
                results
          )
        ]
