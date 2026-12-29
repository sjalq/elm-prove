module Mutations exposing (run)

{-| Exercise the actual command on corrupted exports and the runner on
independent suites. A crash, timeout or empty result is never a rejection.
-}

import CliCases as Cli
import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit as J exposing (Key(..), Path, tagged)
import Projects
import Scenario as S


type alias Mutation =
    ( String, Task E.Value )


reject : Context -> String -> String -> List String -> E.Value -> Mutation -> Task ()
reject ctx dir bundle flags original ( name, change ) =
    let
        write value =
            let
                text =
                    E.encode 0 value
            in
            if text == E.encode 0 original then
                Failed "Ineffective edit"

            else
                IO.write bundle text

        denied report =
            IO.check "Expected a JSON rejection"
                (not report.ok && (not (List.isEmpty report.errors) || List.any (not << .passed) report.results))
    in
    change
        |> andThen write
        |> andThen (\_ -> Cli.report 1 (Cli.command ctx dir ([ "replay", bundle, "--json" ] ++ flags)))
        |> andThen denied
        |> IO.label name


forge : Context -> String -> Task ()
forge ctx dir =
    let
        path =
            dir ++ "/stack.json"

        forged data =
            let
                cert =
                    [ Field "certificates", Index 0, Field "certificate" ]

                set key =
                    J.replace (cert ++ [ Field key ])

                int n =
                    tagged "EInt" [ ( "n", E.int n ) ]

                false =
                    tagged "FFalse" []

                nodes step =
                    E.list identity [ step ]
            in
            IO.each (reject ctx ctx.root path [] data)
                [ ( "forged goal", set "goal" (tagged "FEq" [ ( "a", int 0 ), ( "b", int 1 ) ]) data )
                , ( "forward reference", set "nodes" (nodes (tagged "NSym" [ ( "i", E.int 99 ) ])) data )
                , ( "open assumption", set "goal" false data |> andThen (set "nodes" (nodes (tagged "NAssume" [ ( "p", false ) ]))) )
                ]
    in
    IO.success (Cli.command ctx ctx.root [ "check", "examples/stack", "--certificate=" ++ path ])
        |> andThen (\_ -> IO.read path)
        |> andThen (IO.json D.value)
        |> andThen forged


modes : Context -> String -> Task ()
modes ctx dir =
    let
        scratch =
            dir ++ "/tmp"

        copy name =
            IO.copy (ctx.tests ++ "/" ++ name) (dir ++ "/" ++ name)

        driver name =
            String.endsWith ".elm" name || List.member name [ "run-elm-tests.js", "worker.js" ]

        suite mode =
            String.replace "MODE"
                mode
                """module ProverTest exposing (suite)

import Expect
import Test

suite : Test.Test
suite =
    Test.describe "mode"
        [ Test.test "ordinary" (\\_ -> Expect.pass)
        , Test.MODE (Test.test "selected" (\\_ -> Expect.pass))
        ]
"""

        runMode ( mode, label ) =
            let
                cmd =
                    IO.process dir ctx.node [ "run-elm-tests.js" ]

                check result =
                    IO.check ("Test." ++ mode ++ " was not detected.\n" ++ result.stderr)
                        (String.contains "FAIL (1/1 passed" result.stdout
                            && String.contains label result.stdout
                            && String.contains "Test.only or Test.skip" result.stderr
                        )
            in
            IO.write (dir ++ "/ProverTest.elm") (suite mode)
                |> andThen (\_ -> IO.run 1 { cmd | env = [ ( "TMPDIR", scratch ) ] })
                |> andThen check
                |> andThen (\_ -> IO.list scratch)
                |> andThen (List.isEmpty >> IO.check "Private compiler output was left behind")
    in
    IO.all
        [ Projects.manifest ctx.tests dir
        , IO.list ctx.tests |> andThen (List.filter driver >> IO.each copy)
        , IO.each (\name -> IO.copy (ctx.root ++ "/src/Prover/" ++ name) (dir ++ "/Prover/" ++ name)) [ "Graph.elm", "Numeric.elm", "Int64.elm" ]
        , IO.mkdir scratch
        , IO.each runMode [ ( "only", "selected" ), ( "skip", "ordinary" ) ]
        ]


cases : String
cases =
    """module Cases exposing (..)
import Proof exposing (Proof, claim, equal, refl)

label : Int -> Proof
label n = claim (equal (n + 1) (n + 1)) refl

calc = claim (equal (1 + 2) 3) refl
"""


certificate : String -> List E.Value -> Task Path
certificate name entries =
    let
        named ( _, entry ) =
            D.decodeValue (D.field "name" D.string) entry == Ok ("Cases." ++ name)
    in
    case List.filter named (List.indexedMap Tuple.pair entries) of
        [ ( i, _ ) ] ->
            Done [ Field "certificates", Index i, Field "certificate" ]

        _ ->
            Failed ("Missing or duplicate certificate " ++ name)


node : E.Value -> String -> Path -> Task Path
node data tag path =
    let
        nodes =
            path ++ [ Field "nodes" ]
    in
    J.at nodes (D.list D.value) data |> andThen (J.findTag tag) |> IO.map (\i -> nodes ++ [ Index i ])


corrupt : E.Value -> (Mutation -> Task ()) -> Task ()
corrupt data check =
    let
        missing path _ keys out =
            List.foldl (\key -> (::) ( "missing " ++ key, J.drop path key data )) out keys

        removed =
            J.objects missing data []

        mutations first rest calc intro compute =
            let
                set path names value =
                    J.replace (path ++ List.map Field names) value data
            in
            IO.each check
                [ ( "wrong source", set [ Field "files", Index 0 ] [ "content" ] (E.string (String.replace "1 + 2" "1 + 3" cases)) )
                , ( "goal", set calc [ "goal" ] (tagged "FTrue" []) )
                , ( "unknown tag", set compute [ "tag" ] (E.string "NUnknown") )
                , ( "wrong rule", set intro [ "tag" ] (E.string "NSym") )
                , ( "negative fuel", set compute [ "fr" ] (E.int -1) )
                , ( "insufficient fuel", set compute [ "fl" ] (E.int 0) )
                , ( "bad premise index", set intro [ "i" ] (E.int 1) )
                , ( "wrong binder name", set intro [ "x", "name" ] (E.string "other") )
                , ( "wrong binder sort", set intro [ "x", "sort", "name" ] (E.string "Bool") )
                , ( "altered premise", set compute [ "r", "n" ] (E.int 4) )
                , ( "wrong theorem name", set [ Field "certificates", Index 0 ] [ "name" ] (E.string "Cases.other") )
                , ( "incomplete theorem list", set [] [ "certificates" ] (E.list identity [ first ]) )
                , ( "duplicate theorem", set [] [ "certificates" ] (E.list identity [ first, rest, first ]) )
                ]

        exercise entries =
            case entries of
                [ first, rest ] ->
                    certificate "calc" entries
                        |> andThen
                            (\calc ->
                                certificate "label" entries
                                    |> andThen (node data "NForAllIntro")
                                    |> andThen (\intro -> node data "NCompute" calc |> andThen (mutations first rest calc intro))
                            )

                _ ->
                    Failed "Expected both exported theorems"
    in
    IO.check "No bundle fields checked" (not (List.isEmpty removed))
        |> andThen (\_ -> IO.each check removed)
        |> andThen (\_ -> J.at [ Field "certificates" ] (D.list D.value) data)
        |> andThen exercise
        |> andThen (\_ -> IO.log ("CLI rejected " ++ String.fromInt (List.length removed) ++ " field deletions and 13 corruptions."))


nested : Context -> String -> Task ()
nested ctx dir =
    let
        input =
            dir ++ "/Cases.elm"

        path =
            dir ++ "/cases.cert.json"

        verified args =
            Cli.report 0 (Cli.command ctx dir (args ++ [ "--spec", "--json" ]))
                |> andThen (\r -> IO.check (S.details r) (r.ok && List.length r.results == 2 && List.all S.verified r.results))
    in
    IO.all
        [ IO.write input cases
        , verified [ "check", input, "--certificate", path ]
        , verified [ "replay", path ]
        ]
        |> andThen (\_ -> IO.read path)
        |> andThen (IO.json D.value)
        |> andThen (\data -> corrupt data (reject ctx dir path [ "--spec" ] data))


empty : Context -> String -> Task ()
empty ctx dir =
    IO.all
        [ Cli.failure ctx ctx.root [ "check", dir, "--spec" ] [ "no Elm source" ]
        , IO.write (dir ++ "/Empty.elm") "module Empty exposing (..)\nvalue = 42\n"
        , Cli.failure ctx ctx.root [ "check", dir, "--spec" ] [ "no proof declarations" ]
        ]


run : Context -> Task ()
run ctx =
    let
        test ( name, job ) =
            IO.temporary (ctx.work ++ "/" ++ name ++ "-") (job ctx) |> IO.label name
    in
    IO.each test [ ( "forge", forge ), ( "modes", modes ), ( "nested", nested ), ( "empty", empty ) ]
        |> andThen (\_ -> IO.log "Forged certificates, focused and skipped tests and empty suites all rejected.")
