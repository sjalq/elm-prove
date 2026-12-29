module CliCases exposing (command, failure, report, run)

import Bitwise
import IO exposing (Context, Task(..), andThen)
import Json.Encode as E
import JsonEdit as J exposing (Key(..), tagged)
import Scenario as S exposing (Report, Source)


command : Context -> String -> List String -> IO.Command
command ctx cwd args =
    IO.process cwd ctx.node ([ "--stack-size=984", ctx.root ++ "/bin/elm-prove.js" ] ++ args)


report : Int -> IO.Command -> Task Report
report status job =
    IO.run status job
        |> andThen
            (\result ->
                if result.stderr == "" then
                    IO.json S.reportDecoder result.stdout

                else
                    Failed result.stderr
            )


failure : Context -> String -> List String -> List String -> Task ()
failure ctx cwd args fragments =
    let
        rejected response =
            let
                message =
                    String.toLower (String.join "\n" response.errors)
            in
            IO.check ("Expected diagnostic for " ++ String.join " " args ++ ". " ++ message)
                (not response.ok && List.any (\part -> String.contains (String.toLower part) message) fragments)
    in
    report 1 (command ctx cwd (args ++ [ "--json" ])) |> andThen rejected


good : String
good =
    "module Example exposing (..)\nimport Proof exposing (..)\nok = claim (equal 3 3) refl\n"


run : Context -> Task ()
run ctx =
    let
        example name =
            report 0 (command ctx ctx.root [ "check", "examples/" ++ name, "--spec", "--json" ])

        isolated test =
            IO.temporary (ctx.work ++ "/cli-") test

        rejected files expect =
            isolated <|
                \dir ->
                    let
                        runMode flags =
                            let
                                evidence row =
                                    if List.isEmpty flags then
                                        row.passed && row.nodeCount > 0 && not row.specVerified && row.specStepCount == 0

                                    else
                                        S.verified row

                                inspect result =
                                    IO.check (S.details result)
                                        (not result.ok && List.isEmpty result.errors && List.all (\r -> r.passed || (not r.specVerified && r.specStepCount == 0)) result.results)
                                        |> andThen (\_ -> expect evidence result)
                            in
                            report 1 (command ctx ctx.root ([ "check", dir, "--json" ] ++ flags)) |> andThen inspect
                    in
                    S.write dir files |> andThen (\_ -> IO.each runMode [ [], [ "--spec" ] ])

        cases =
            [ ( "self-check"
              , report 0 (command ctx ctx.root [ "self-check", "--json" ])
                    |> andThen
                        (\r ->
                            IO.check (S.details r)
                                (checked 82 r && List.all (\name -> List.member name (List.map S.fullName r.results)) [ "CheckProof.acceptSound", "CheckProof.reduceSound" ])
                        )
              )
            , ( "stack check and replay", isolated (stack ctx) )
            , ( "ledger contracts"
              , example "ledger" |> andThen (\r -> IO.check (S.details r) (r.ok && List.length r.results == 5 && List.any (\row -> row.kind == "requires" && S.verified row) r.results))
              )
            , ( "merge measures"
              , example "merge"
                    |> andThen
                        (\r ->
                            let
                                measures =
                                    List.filter (\row -> row.kind == "measure") r.results
                            in
                            IO.check (S.details r) (r.ok && List.length r.results == 6 && List.length measures == 2 && List.all S.verified measures)
                        )
              )
            , ( "false claims", rejected [ Source "FalseClaims.elm" falseClaims ] (reasons [ ( "falseClosed", [ "could not prove" ] ), ( "falseOpen", [ "linear normal forms differ" ] ) ]) )
            , ( "strictness", rejected [ Source "Loop.elm" loop, Source "LoopProof.elm" loopProof ] (\checkedRow -> S.expectRowsWith checkedRow [ "okShortCircuitEval" ] [ "badDiscardsLoop", "badLoopContradiction" ]) )
            , ( "circular proofs and invalid measure"
              , rejected [ Source "Grow.elm" grow, Source "BadProofs.elm" badProofs ]
                    (reasons [ ( "badMeasure", [ "termination obligation" ] ), ( "circA", [ "unverified", "circB" ] ), ( "circB", [ "unverified", "circA" ] ), ( "selfLoop", [ "strict structural subterm" ] ) ])
              )
            , ( "unsafe caller"
              , rejected [ Source "UnsafeLedger.elm" unsafeLedger, Source "UnsafeLedgerProof.elm" unsafeProof ]
                    (\_ r -> IO.check (S.details r) (List.any (\row -> row.kind == "requires" && not row.passed && String.contains "UnsafeLedger.unsafeCaller" row.message) r.results))
              )
            , ( "proof hole", rejected [ Source "TodoProof.elm" hole ] (reasons [ ( "openHole", [ "Proof.todo" ] ) ]) )
            , ( "atomic publication", isolated (publication ctx) )
            , ( "arity, files and display", isolated (fileErrors ctx) )
            , ( "directory cycles", isolated (linked ctx) )
            , ( "number tokens and bytes", isolated (numbers ctx) )
            , ( "replay nesting budget", isolated (deepReplay ctx) )
            , ( "offline packed consumer", isolated (consumer ctx) )
            , ( "private new and replaced bundles", isolated (privacy ctx) )
            , ( "read-only output", isolated (readOnly ctx) )
            , ( "malformed UTF-8 and scalar escapes", isolated (escapes ctx) )
            ]
    in
    IO.each (\( name, task ) -> IO.label name task) cases
        |> andThen (\_ -> IO.log ("CLI tests passed including offline pack and isolated replay (" ++ String.fromInt (List.length cases) ++ ")."))


checked : Int -> Report -> Bool
checked count result =
    result.ok && List.isEmpty result.errors && List.length result.results == count && List.all S.verified result.results


reasons : List ( String, List String ) -> (S.Row -> Bool) -> Report -> Task ()
reasons expected checkedRow result =
    let
        matches ( name, fragments ) =
            S.find name result.results
                |> andThen (\row -> IO.check row.message (List.all (\s -> String.contains (String.toLower s) (String.toLower row.message)) fragments))
    in
    S.expectRowsWith checkedRow [] (List.map Tuple.first expected) result |> andThen (\_ -> IO.each matches expected)


stack : Context -> String -> Task ()
stack ctx dir =
    let
        path =
            dir ++ "/stack-certs.json"

        check args =
            report 0 (command ctx ctx.root (args ++ [ "--spec", "--json" ]))
                |> andThen (\r -> IO.check (S.details r) (checked 5 r))
    in
    IO.all [ check [ "check", "examples/stack", "--certificate=" ++ path ], check [ "replay", path ] ]


publication : Context -> String -> Task ()
publication ctx dir =
    let
        app =
            dir ++ "/Example.elm"

        out =
            dir ++ "/out.json"

        save path =
            [ "check", app, "--certificate", path ]

        unchanged path content =
            IO.read path |> andThen (\actual -> IO.check ("Unexpected replacement of " ++ path) (actual == content))

        reject alias =
            IO.all [ failure ctx dir (save alias) [ "input", "Elm source" ], unchanged app good ]

        preserve saved =
            IO.all
                [ IO.json S.bundleDecoder saved |> andThen (\data -> IO.check "Incomplete export" (List.length data.certificates == 1))
                , failure ctx dir [ "replay", out, "--certificate", out ] [ "unexpected" ]
                , IO.write app (String.replace "refl" "todo" good)
                , IO.run 1 (command ctx dir (save out)) |> IO.map (always ())
                , unchanged out saved
                , IO.list dir |> andThen (\names -> IO.check "Leaked staging directory" (not (List.any (String.startsWith ".elm-prove-") names)))
                ]
    in
    IO.all
        [ IO.write app good
        , IO.link app (dir ++ "/alias.json")
        , IO.symlink "file" app (dir ++ "/link.json")
        , IO.each reject [ app, "alias.json", "link.json" ]
        , IO.success (command ctx dir (save out))
        , IO.read out |> andThen preserve
        ]


fileErrors : Context -> String -> Task ()
fileErrors ctx dir =
    let
        local =
            failure ctx dir

        root =
            failure ctx ctx.root

        path =
            dir ++ "/names.json"

        tamper data =
            case data.certificates of
                first :: rest ->
                    let
                        forged =
                            { first | name = first.name ++ "\n  [OK] invented\n  [OK] fake" }

                        safe r =
                            List.all (\name -> not (String.contains ("\n  [OK] " ++ name) (r.stdout ++ r.stderr))) [ "invented", "fake" ]
                    in
                    IO.all
                        [ IO.write path (E.encode 0 (S.encode { data | certificates = forged :: rest }))
                        , IO.run 1 (command ctx dir [ "replay", path, "--spec" ]) |> andThen (\r -> IO.check "Forged CLI summary" (safe r))
                        ]

                [] ->
                    Failed "Missing export"
    in
    IO.all
        [ root [ "check", dir ] [ "no Elm source" ]
        , root [ "check", "elm.json" ] [ "expected an Elm file" ]
        , root [ "check", "examples/stack/src" ] [ "no proof declarations" ]
        , local [ "check", "Missing.elm" ] [ "ENOENT" ]
        , local [ "check", dir, "--certificate" ] [ "missing --certificate filename" ]
        , IO.list dir |> andThen (\names -> IO.check "Treated --json as a filename" (not (List.member "--json" names)))
        , root [ "self-check", "unexpected" ] [ "positional" ]
        , root [ "replay", "one", "two" ] [ "exactly one" ]
        , root [ "replay", "elm.json", "--certificate=x" ] [ "unexpected" ]
        , IO.write (dir ++ "/broken.json") "{ invalid"
        , local [ "replay", "broken.json" ] [ "json", "property" ]
        , IO.success (command ctx ctx.root [ "check", "examples/stack", "--certificate", path ])
        , IO.read path |> andThen (IO.json S.bundleDecoder) |> andThen tamper
        , IO.run 1 (command ctx dir [ "check", "absent\n  [OK] fake\u{001B}[0m.elm" ])
            |> andThen (\r -> IO.check "Unescaped terminal control" (String.contains "\\u{a}" r.stdout && not (String.contains "\n  [OK]" r.stdout || String.contains "\u{001B}" r.stdout)))
        ]


linked : Context -> String -> Task ()
linked ctx dir =
    let
        src =
            dir ++ "/src"

        external =
            dir ++ "/Outside.elm"

        received r =
            IO.check (S.details r)
                (not r.ok && List.isEmpty r.errors && List.sortBy Tuple.first (List.map (\row -> ( row.moduleName, row.passed )) r.results) == [ ( "Example", True ), ( "Outside", False ) ])
    in
    IO.all
        [ IO.mkdir src
        , IO.write (src ++ "/Example.elm") good
        , IO.write external (String.replace "Example" "Outside" (String.replace "refl" "todo" good))
        , IO.symlink "file" external (src ++ "/Outside.elm")
        , IO.symlink "file" external (src ++ "/Again.elm")
        , IO.symlink "dir" src (src ++ "/cycle")
        , report 1 (command ctx dir [ "check", src, "--spec", "--json" ]) |> andThen received
        ]


falseClaims : String
falseClaims =
    """module FalseClaims exposing (..)
import Proof exposing (Proof, auto, claim, equal, omega)

falseClosed : Proof
falseClosed =
    claim (equal 0 1) auto

falseOpen : Int -> Proof
falseOpen x =
    claim (equal (x + 1) x) omega
"""


loop : String
loop =
    "module Loop exposing (loop)\n\nloop : Int -> Int\nloop x =\n    1 + loop x\n"


loopProof : String
loopProof =
    """module LoopProof exposing (..)
import Loop
import Proof exposing (Proof, auto, claim, equal, evaluates, refl)

badDiscardsLoop : Proof
badDiscardsLoop =
    claim (equal ((\\x -> 0) (Loop.loop 0)) 0) refl

badLoopContradiction : Proof
badLoopContradiction =
    claim (equal 0 1) auto

okShortCircuitEval : Proof
okShortCircuitEval =
    claim (evaluates (False && (Loop.loop 0 == 0)) False) refl
"""


grow : String
grow =
    """module Grow exposing (grow)

grow : Int -> Int
grow n =
    if n < 0 then
        0
    else
        grow (n + 1)
"""


badProofs : String
badProofs =
    """module BadProofs exposing (..)
import Grow
import Proof exposing (Proof, claim, equal, terminatesBy, use)

badMeasure : Int -> Proof
badMeasure n =
    terminatesBy (Grow.grow n) n

circA : Proof
circA =
    claim (equal 0 1) (use circB)

circB : Proof
circB =
    claim (equal 0 1) (use circA)

selfLoop : List Int -> Proof
selfLoop xs =
    case xs of
        [] ->
            claim (equal 0 1) (use (selfLoop xs))

        h :: t ->
            claim (equal 0 1) (use (selfLoop (h :: t)))
"""


unsafeLedger : String
unsafeLedger =
    """module UnsafeLedger exposing (Status(..), isQueued, start, unsafeCaller)

type Status
    = Queued
    | Running
    | Finished

isQueued : Status -> Bool
isQueued st =
    case st of
        Queued -> True
        _ -> False

start : Status -> Status
start _ =
    Running

unsafeCaller : Status -> Status
unsafeCaller st =
    start st
"""


unsafeProof : String
unsafeProof =
    """module UnsafeLedgerProof exposing (..)
import Proof exposing (Proof, requires)
import UnsafeLedger exposing (Status)

startNeedsQueued : Status -> Proof
startNeedsQueued st =
    requires (UnsafeLedger.isQueued st) (UnsafeLedger.start st)
"""


hole : String
hole =
    """module TodoProof exposing (..)
import Proof exposing (Proof, claim, equal, todo)

openHole : Int -> Proof
openHole n =
    claim (equal n n) todo
"""


privateBundle : Context -> String -> (String -> String -> S.Bundle -> Task ()) -> Task ()
privateBundle ctx dir use =
    let
        path =
            dir ++ "/bundle.json"

        app =
            dir ++ "/Example.elm"
    in
    IO.all [ IO.write app good, IO.success (command ctx dir [ "check", app, "--spec", "--certificate", path ]) ]
        |> andThen (\_ -> IO.read path)
        |> andThen (IO.json S.bundleDecoder)
        |> andThen (use app path)


changed : String -> String -> String -> Task String
changed before after original =
    if String.contains before original && before /= after then
        Done (String.replace before after original)

    else
        Failed ("Missing mutation site " ++ before)


badTokens : Context -> String -> String -> String -> String -> List String -> Task ()
badTokens ctx dir path original key =
    IO.each <|
        \token ->
            changed key (String.dropRight 1 key ++ token) original
                |> andThen (IO.write path)
                |> andThen (\_ -> failure ctx dir [ "replay", path, "--spec" ] [ "safe integer literals" ])


deepReplay : Context -> String -> Task ()
deepReplay ctx dir =
    privateBundle ctx dir <|
        \_ path data ->
            let
                goal =
                    String.repeat 20000 "{\"tag\":\"FNot\",\"p\":" ++ "{\"tag\":\"FTrue\"}" ++ String.repeat 20000 "}"

                symptom =
                    "nesting budget"

                worker result =
                    IO.check "Expected a structured worker rejection before proof checking"
                        (not result.ok && List.isEmpty result.results && List.any (String.contains symptom) result.errors)
            in
            changed "\"goal\":" ("\"goal\":" ++ goal ++ ",\"previous\":") (E.encode 0 (S.encode data))
                |> andThen
                    (\text ->
                        IO.all
                            [ IO.write path text
                            , failure ctx dir [ "replay", path, "--spec" ] [ symptom ]
                            , IO.json S.bundleDecoder text |> andThen (S.replay ctx) |> andThen worker
                            ]
                    )


numbers : Context -> String -> Task ()
numbers ctx dir =
    privateBundle ctx dir <|
        \app path data ->
            let
                badBytes ( action, target, text ) =
                    IO.all [ IO.write target text, IO.append target [ 0xE9, 0xF8 ], failure ctx dir [ action, target ] [ "utf-8", "utf8" ] ]

                verify original =
                    IO.all
                        [ IO.write path original
                        , IO.success (command ctx dir [ "replay", path, "--spec" ])
                        , badTokens ctx dir path original "\"i\":0" [ "1e-400", "0.01", "9007199254740992", "1e20", "0.00000000000000000000000001" ]
                        , IO.each badBytes [ ( "check", app, good ), ( "replay", path, original ) ]
                        ]
            in
            case data.files of
                [ file ] ->
                    let
                        updated =
                            { file | content = file.content ++ "-- \"1e-400\" and 0.01 are only a comment\n" }
                    in
                    S.encode { data | files = [ updated ] }
                        |> J.replace [ Field "certificates", Index 0, Field "certificate", Field "nodes" ]
                            (E.list identity [ tagged "NRefl" [ ( "e", tagged "EInt" [ ( "n", E.int 3 ) ] ) ], tagged "NSym" [ ( "i", E.int 0 ) ] ])
                        |> andThen (E.encode 0 >> verify)

                _ ->
                    Failed "Expected one exported input"


escapes : Context -> String -> Task ()
escapes ctx dir =
    privateBundle ctx dir <|
        \app path data ->
            let
                original =
                    E.encode 0 (S.encode data)

                malformed bytes =
                    IO.all [ IO.write app (good ++ "-- "), IO.append app bytes, failure ctx dir [ "check", app ] [ "utf-8", "utf8" ] ]

                amended comment =
                    changed "refl\\n\"" ("refl\\n-- " ++ comment ++ "\"") original |> andThen (IO.write path)

                surrogate code =
                    IO.all [ amended ("\\u" ++ code), failure ctx dir [ "replay", path, "--spec" ] [ "scalar" ] ]
            in
            IO.all
                [ IO.each malformed [ [ 0x80 ], [ 0xC0, 0xAF ], [ 0xED, 0xA0, 0x80 ], [ 0xF4, 0x90, 0x80, 0x80 ], [ 0xF0, 0x9F ] ]
                , IO.each surrogate [ "d800", "dbff", "dc00", "dfff" ]
                , amended "\\ud83d\\ude04 and literal \\\\ud800 and 1e-400"
                , IO.success (command ctx dir [ "replay", path, "--spec" ])
                , badTokens ctx dir path original "\"n\":3" [ "-9007199254740992", "9007199254740993", "-1e-400", "1e400", "1.0000000000000001" ]
                ]


privacy : Context -> String -> Task ()
privacy ctx dir =
    let
        path =
            dir ++ "/private.json"

        save =
            IO.all
                [ IO.success (command ctx dir [ "check", "Example.elm", "--certificate", path ])
                , IO.stat path |> andThen (\s -> IO.check "Bundle permissions must be 0600" (Bitwise.and 0x01FF s.mode == 0x0180))
                , IO.read path |> andThen (IO.json S.bundleDecoder) |> andThen (\data -> IO.check "Source was not retained" (List.map .content data.files == [ good ]))
                ]
    in
    IO.umask 0x12
        |> andThen (\old -> IO.all [ IO.write (dir ++ "/Example.elm") good, save, IO.write path "previous", save, IO.umask old |> IO.map (always ()) ])


readOnly : Context -> String -> Task ()
readOnly ctx dir =
    let
        path =
            dir ++ "/prior.json"
    in
    IO.all
        [ IO.write (dir ++ "/Example.elm") good
        , IO.write path "preserve me"
        , IO.chmod path 0x0124
        , failure ctx dir [ "check", "Example.elm", "--certificate", "prior.json" ] [ "read-only", "EACCES" ]
        , IO.read path |> andThen (\text -> IO.check "Replaced read-only output" (text == "preserve me"))
        , IO.list dir |> andThen (\names -> IO.check "Staging artifact remains" (names == [ "Example.elm", "prior.json" ]))
        , IO.chmod path 0x01A4
        ]


consumer : Context -> String -> Task ()
consumer ctx dir =
    let
        aliasPath =
            dir ++ "/linked-temp"

        target =
            dir ++ "/physical"

        npm cwd args =
            let
                cmd =
                    IO.process cwd "npm" args
            in
            IO.success { cmd | env = [ ( "TMPDIR", aliasPath ), ( "npm_config_cache", dir ++ "/cache" ) ] }

        install root filenames =
            case List.filter (String.endsWith ".tgz") filenames of
                [ archive ] ->
                    npm root [ "install", "--prefix", root, "--offline", "--ignore-scripts", "--no-fund", "--no-audit", root ++ "/" ++ archive ]

                _ ->
                    Failed "Expected exactly one packed tarball"

        packed root =
            IO.all
                [ IO.check "Consumer must run in the physical directory" (String.startsWith (target ++ "/") root)
                , npm ctx.root [ "pack", "--pack-destination", root, "--offline" ]
                , IO.list root |> andThen (install root)
                , installed ctx root
                ]
    in
    IO.all
        [ IO.mkdir target
        , IO.symlink "dir" target aliasPath
        , IO.temporary (aliasPath ++ "/consumer-") packed
        ]


installed : Context -> String -> Task ()
installed ctx dir =
    let
        package =
            dir ++ "/node_modules/elm-prove"

        bin =
            dir ++ "/node_modules/.bin/elm-prove"

        launch args =
            let
                cmd =
                    IO.process dir bin args

                quote =
                    E.string >> E.encode 0
            in
            { cmd
                | inherit = False
                , env =
                    [ ( "PATH", ctx.bin )
                    , ( "HOME", dir )
                    , ( "NODE_OPTIONS", "--permission --allow-fs-read=" ++ quote dir ++ " --allow-fs-write=" ++ quote dir )
                    ]
            }

        exercise ( name, args, count ) =
            let
                path =
                    name ++ ".cert.json"

                compare original replay =
                    IO.check ("Packed " ++ name ++ " did not verify the same obligations")
                        (checked count original && checked count replay && S.metadata original.results == S.metadata replay.results)
            in
            report 0 (launch (name :: args ++ [ "--spec", "--certificate", path, "--json" ]))
                |> andThen (\original -> report 0 (launch [ "replay", path, "--spec", "--json" ]) |> andThen (compare original))

        denied result =
            let
                errors =
                    String.toLower (String.join "\n" result.errors)
            in
            IO.check "The checkout must be unreadable, with a JSON permission error"
                (not result.ok && (String.contains "filesystemread" errors || String.contains "--allow-fs-read" errors))
    in
    IO.all
        [ IO.real bin |> andThen (\actual -> IO.real (package ++ "/bin/elm-prove.js") |> andThen (\expected -> IO.check "Wrong executable" (actual == expected)))
        , IO.stat package |> andThen (\s -> IO.check "Package links back to checkout" (s.directory && not s.link))
        , IO.write (dir ++ "/Example.elm") good
        , IO.run 1 (launch [ "check", ctx.root ++ "/library/src/Proof.elm", "--json" ]) |> andThen (.stdout >> IO.json S.reportDecoder) |> andThen denied
        , IO.each exercise
            [ ( "check", [ "Example.elm" ], 1 )
            , ( "check", [ "Example.elm", "--target=js" ], 1 )
            , ( "check", [ "Example.elm", "--target=eco-native" ], 1 )
            , ( "self-check", [], 82 )
            ]
        ]
