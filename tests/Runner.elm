port module Runner exposing (main)

import Architecture
import Bootstrap
import BranchMutations
import Certificates
import CliCases
import Compatibility
import Differential
import ElmTests
import IO exposing (Context, Task(..), andThen)
import Json.Encode as E
import Mutations
import Regressions
import TargetCli
import TargetProbes
import WorkerCases


port output : E.Value -> Cmd msg


port input : (E.Value -> msg) -> Sub msg


type Model
    = Waiting (E.Value -> Task ())
    | Ending Int


main : Program Context Model E.Value
main =
    Platform.worker
        { init = \ctx -> advance (jobs ctx)
        , update =
            \reply state ->
                case state of
                    Waiting resume ->
                        advance (resume reply)

                    Ending status ->
                        exit status
        , subscriptions = \_ -> input identity
        }


exit : Int -> ( Model, Cmd E.Value )
exit code =
    ( Ending code, output (E.object [ ( "op", E.string "exit" ), ( "status", E.int code ) ]) )


advance : Task () -> ( Model, Cmd E.Value )
advance task =
    case task of
        Done () ->
            exit 0

        Failed reason ->
            ( Ending 1, output (E.object [ ( "op", E.string "stderr" ), ( "text", E.string (reason ++ "\n") ) ]) )

        Perform request resume ->
            ( Waiting resume, output request )


jobs : Context -> Task ()
jobs ctx =
    let
        build =
            IO.success (IO.process ctx.root "npm" [ "run", "build" ])

        -- Packing rebuilds dist. Keep it separate from all consumers.
        boundaries =
            IO.all [ paired ctx "elm" "regressions", bounded ctx [ "cli" ] ]

        mutations =
            paired ctx "certificates" "mutations"

        suite =
            IO.all
                [ sources ctx
                , bounded ctx [ "architecture" ]
                , build
                , boundaries
                , paired ctx "differential" "bootstrap"
                , BranchMutations.run ctx
                , mutations
                , selfCheck ctx
                ]
    in
    if ctx.child then
        childJob ctx

    else
        case ctx.args of
            [] ->
                bounded ctx [ "elm" ]

            [ "all" ] ->
                suite

            "release" :: args ->
                IO.all [ TargetProbes.eco ctx args, suite ]

            [ "sources" ] ->
                sources ctx

            [ "boundaries" ] ->
                IO.all [ build, boundaries ]

            [ "test-cli" ] ->
                IO.all [ build, paired ctx "regressions" "bootstrap", bounded ctx [ "cli" ], mutations ]

            "eco" :: args ->
                TargetProbes.eco ctx args

            [ "mutate" ] ->
                IO.all [ build, BranchMutations.run ctx, bounded ctx [ "bootstrap" ], mutations ]

            [ "branches" ] ->
                BranchMutations.run ctx

            "differential" :: _ ->
                IO.all [ build, bounded ctx ctx.args ]

            _ ->
                bounded ctx ctx.args


childJob : Context -> Task ()
childJob ctx =
    case ctx.args of
        [ "elm" ] ->
            ElmTests.suite ctx

        [ "regressions" ] ->
            let
                cases =
                    Regressions.cases ctx ++ Compatibility.cases ctx ++ WorkerCases.cases ctx
            in
            IO.each (\( name, task ) -> IO.label name task) cases
                |> andThen (\_ -> IO.log ("Worker regression tests passed (" ++ String.fromInt (List.length cases) ++ ")."))

        [ "cli" ] ->
            IO.all [ CliCases.run ctx, TargetCli.run ctx ]

        [ "targets" ] ->
            TargetCli.run ctx

        [ "architecture" ] ->
            Architecture.run ctx

        "differential" :: args ->
            Differential.run ctx args

        [ "bootstrap" ] ->
            Bootstrap.run ctx

        [ "certificates" ] ->
            Certificates.run ctx

        [ "mutations" ] ->
            Mutations.run ctx

        _ ->
            Failed ("Unknown test command " ++ String.join " " ctx.args)


selfCheck : Context -> Task ()
selfCheck ctx =
    let
        verify result =
            let
                header =
                    "elm-prove self-check: PASS (82/82 verified, 82 Spec.Theorem)"

                rows =
                    List.filter (String.startsWith "  [OK]") (String.lines result.stdout)
            in
            IO.all
                [ IO.stdout result.stdout
                , IO.check "Incomplete final self-check"
                    (result.stderr
                        == ""
                        && String.startsWith header result.stdout
                        && List.length rows
                        == 82
                        && List.any (String.contains "CheckProof.acceptSound ") rows
                    )
                ]
    in
    IO.run 0 (CliCases.command ctx ctx.root [ "self-check" ]) |> andThen verify


{-| A process outside the Elm event loop enforces the wall clock even
when a parser, reducer or port send never returns.
-}
job : Context -> List String -> IO.Command
job ctx args =
    let
        flags =
            E.object
                [ ( "root", E.string ctx.root )
                , ( "tests", E.string ctx.tests )
                , ( "driver", E.string ctx.driver )
                , ( "work", E.string ctx.work )
                , ( "scratch", E.string ctx.scratch )
                , ( "node", E.string ctx.node )
                , ( "bin", E.string ctx.bin )
                , ( "child", E.bool True )
                , ( "args", E.list E.string args )
                ]

        child =
            IO.probe ctx ctx.driver "Runner" flags
    in
    { child | timeout = 90000, supervise = True }


finish : List String -> IO.Outcome -> Task ()
finish args result =
    IO.all
        [ IO.stdout result.stdout
        , IO.stderr
            (if String.startsWith "ready\n" result.stderr then
                String.dropLeft 6 result.stderr

             else
                result.stderr
            )
        , IO.check (String.join " " args ++ " did not complete successfully. " ++ String.join " " (List.filterMap identity [ result.error, result.signal ]))
            (String.startsWith "ready\n" result.stderr && result.status == Just 0 && result.error == Nothing && result.signal == Nothing)
        ]


bounded : Context -> List String -> Task ()
bounded ctx args =
    IO.exec (job ctx args) |> andThen (finish args)


paired : Context -> String -> String -> Task ()
paired ctx a b =
    IO.execPair (job ctx [ a ]) (job ctx [ b ])
        |> andThen (\( left, right ) -> IO.all [ finish [ a ] left, finish [ b ] right ])


sources : Context -> Task ()
sources ctx =
    let
        make dir targets =
            IO.success (IO.process dir "elm" ([ "make" ] ++ targets ++ [ "--output=/dev/null" ]))

        example ( folder, proof ) =
            make (ctx.root ++ "/examples/" ++ folder) [ "proofs/" ++ proof ++ ".elm" ]
    in
    IO.all
        [ make ctx.root [ "proofs/ElmProof.elm", "proofs/CheckProof.elm", "library/src/Proof.elm" ]
        , IO.each example [ ( "stack", "StackProofs" ), ( "ledger", "OperationLedgerProofs" ), ( "merge", "MergeProofs" ) ]
        , IO.log "Stock Elm compiled the proof library, self-proofs and three examples."
        ]
