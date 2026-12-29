module Differential exposing (run)

{-| The oracle project only sees elm/core, elm/json and the public Proof
markers. Neither source import nor reduction goes through the prover.
-}

import Dict
import Expressions as X exposing (Expr, Sort(..), domain, maxInt)
import Frontend
import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import Scenario as S exposing (Source)
import TargetProbes


type alias Options =
    { seed : Int, runs : Int }


options : List String -> Result String Options
options =
    let
        parse opts args =
            case args of
                [] ->
                    Ok opts

                token :: rest ->
                    case String.split "=" token of
                        [ key, value ] ->
                            set opts key value rest

                        [ key ] ->
                            case rest of
                                value :: remaining ->
                                    set opts key value remaining

                                [] ->
                                    Err ("Missing value for " ++ key)

                        _ ->
                            Err ("Invalid option " ++ token)

        set opts key value rest =
            let
                valid low high n =
                    low <= n && n <= high
            in
            case ( key, String.toInt value ) of
                ( "--seed", Just n ) ->
                    if valid 0 4294967295 n then
                        parse { opts | seed = n } rest

                    else
                        Err "Expected an unsigned 32-bit seed"

                ( "--runs", Just n ) ->
                    if valid 1 maxInt n then
                        parse { opts | runs = n } rest

                    else
                        Err "Expected a positive run count"

                _ ->
                    Err ("Expected integer --seed or --runs, got " ++ key ++ "=" ++ value)
    in
    parse (Options 20261228 16)


project : Context -> String -> Task ()
project ctx dir =
    let
        dependency name =
            D.at [ "dependencies", "direct", name ] D.string

        empty =
            E.object []

        deps direct =
            E.object [ ( "direct", direct ), ( "indirect", empty ) ]

        manifest version core json =
            E.object
                [ ( "type", E.string "application" )
                , ( "elm-version", E.string version )
                , ( "source-directories", E.list E.string [ "." ] )
                , ( "dependencies", deps (E.object [ ( "elm/core", E.string core ), ( "elm/json", E.string json ) ]) )
                , ( "test-dependencies", deps empty )
                ]
    in
    IO.read (ctx.root ++ "/elm.json")
        |> andThen (IO.json (D.map3 manifest (D.field "elm-version" D.string) (dependency "elm/core") (dependency "elm/json")))
        |> andThen (E.encode 0 >> IO.write (dir ++ "/elm.json"))
        |> andThen (\_ -> IO.copy (ctx.root ++ "/library/src/Proof.elm") (dir ++ "/Proof.elm"))


oracle : Context -> String -> Int -> IO.Command
oracle ctx dir mode =
    IO.probe ctx (dir ++ "/oracle.js") "Oracle" (E.int mode)


runtime : Context -> String -> Int -> D.Decoder a -> Task a
runtime ctx dir mode decoder =
    IO.run 0 (oracle ctx dir mode)
        |> andThen
            (\result ->
                if result.stderr == "ready\n" then
                    IO.json decoder result.stdout

                else
                    Failed ("Oracle failed to load.\n" ++ result.stderr)
            )


partial : Context -> String -> Task ()
partial ctx dir =
    let
        modulus result =
            IO.check "Expected the stock modulus-by-zero error"
                (String.startsWith "ready\n" result.stderr
                    && List.any (\s -> String.contains s (String.toLower result.stderr)) [ "modby", "modulus", "division by zero", "hints/11.md" ]
                )

        loop =
            oracle ctx dir 2

        descendant mode =
            let
                probe =
                    oracle ctx dir mode
            in
            { probe | command = "npm", cwd = dir, args = [ "--silent", "--offline", "run", "probe" ], timeout = 2000 }

        diverges result =
            IO.check ("Expected the stock strict branch to diverge after startup. " ++ result.stderr)
                (result.stderr
                    == "ready\n"
                    && result.stdout
                    == ""
                    && result.status
                    == Nothing
                    && result.error
                    == Just "ETIMEDOUT"
                    && result.signal
                    == Just "SIGKILL"
                )
    in
    IO.all
        [ IO.run 1 (oracle ctx dir 1) |> andThen modulus
        , IO.copy (ctx.tests ++ "/worker.js") (dir ++ "/worker.js")
        , IO.write (dir ++ "/package.json") """{"private":true,"scripts":{"probe":"node worker.js"}}"""
        , IO.run 0 (descendant 3)
            |> andThen (\r -> IO.check "The npm child did not start the stock oracle" (r.stderr == "ready\n" && r.stdout == "[true,true,true,true,true]"))
        , IO.execPair { loop | timeout = 1000 } (descendant 2)
            |> andThen (\( direct, nested ) -> IO.all [ diverges direct, diverges nested ])
        , runtime ctx dir 3 (D.list D.bool) |> andThen ((==) (List.repeat 5 True) >> IO.check "Unexpected Float or signed-zero behavior")
        , runtime ctx dir 4 D.int |> andThen ((==) maxInt >> IO.check "Unexpected stock intermediate overflow result")
        , runtime ctx dir 5 (D.list D.int)
            |> andThen ((==) (List.concat (List.repeat (List.length X.cancellations + 6) [ maxInt - 2, maxInt - 1 ])) >> IO.check "Stock cancellation controls disagree")
        , runtime ctx dir 6 D.bool |> andThen (IO.check "Missing fractional successor counterexample")
        , runtime ctx dir 7 (D.list D.bool) |> andThen ((==) (List.repeat 5 True) >> IO.check "Missing stock fractional arithmetic counterexample")
        ]


reduce : Context -> String -> List Source -> Task (Dict.Dict String E.Value)
reduce ctx dir files =
    IO.run 0 (IO.probe ctx (dir ++ "/reducer.js") "Reduction" (S.encodeFiles files))
        |> andThen (.stdout >> IO.json (D.dict D.value))
        |> andThen
            (\values ->
                case Dict.get "errors" values of
                    Just errors ->
                        Failed (E.encode 0 errors)

                    Nothing ->
                        Done values
            )


literal : Sort -> D.Decoder String
literal sort =
    case sort of
        Boolean ->
            D.map
                (\b ->
                    if b then
                        "True"

                    else
                        "False"
                )
                D.bool

        Integer ->
            D.map (\n -> "(" ++ String.fromInt n ++ ")") D.int

        Character ->
            D.string
                |> D.andThen
                    (\s ->
                        if List.length (String.toList s) == 1 then
                            D.succeed ("'" ++ s ++ "'")

                        else
                            D.fail "Expected a character"
                    )

        Text ->
            D.map (E.string >> E.encode 0) D.string


proofs : Dict.Dict String E.Value -> List Expr -> List E.Value -> Task Source
proofs reduced expressions expected =
    let
        pair ( e, value ) =
            let
                goal term answer =
                    let
                        claim name relation =
                            name ++ String.dropLeft 1 e.name ++ " = claim (" ++ relation ++ " (" ++ term ++ ") " ++ answer ++ ") (compute 512)"
                    in
                    claim "total" "equal" ++ "\n" ++ claim "raw" "evaluates"
            in
            case Dict.get ("Subjects." ++ e.name) reduced of
                Just actual ->
                    if E.encode 0 value == E.encode 0 actual then
                        if e.sort == Integer && D.decodeValue (D.field "negativeZero" D.bool) value == Ok True then
                            Done (goal ("(" ++ e.term ++ ") + 0") "(0)")

                        else
                            IO.decode (literal e.sort) value |> IO.map (goal e.term)

                    else
                        Failed ("Check.reduce disagrees with stock Elm on " ++ e.term ++ " (" ++ E.encode 0 actual ++ " versus " ++ E.encode 0 value ++ ")")

                Nothing ->
                    Failed ("No reduction for " ++ e.name)

        moduleSource claims =
            S.source "Proofs" (X.imports ++ "import Proof exposing (claim, compute, equal, evaluates)\n\n" ++ String.join "\n" claims)
    in
    if List.length expected == List.length expressions && Dict.size reduced == List.length expressions then
        IO.collect pair (List.map2 Tuple.pair expressions expected) |> IO.map moduleSource

    else
        Failed "Subjects, reductions and stock values have different lengths"


compare : Context -> String -> List Expr -> Source -> Task ()
compare ctx dir expressions subjects =
    let
        accept rows =
            IO.check "Expected both computation judgments for every expression" (List.length rows == List.length expressions * 2 && List.all S.verified rows)

        verify source =
            S.write dir [ source ]
                |> andThen (\_ -> IO.compile dir source.path "/dev/null")
                |> andThen (\_ -> S.roundTrip ctx [ source, subjects, domain ])
                |> andThen accept
    in
    runtime ctx dir 0 (D.list D.value)
        |> andThen (\expected -> reduce ctx dir [ subjects, domain ] |> andThen (\reduced -> proofs reduced expressions expected))
        |> andThen verify


unsupported : Context -> String -> Source -> Task ()
unsupported ctx dir subjects =
    let
        wrong =
            S.source "Wrong" "import Subjects\nimport Proof exposing (..)\nwrong = claim (equal Subjects.v0 1) (compute 512)"

        failures =
            [ ( "modBy 0 1", "0" )
            , ( "True && Domain.spin 0", "True" )
            , ( "True && Domain.spin 0", "False" )
            , ( "(9007199254740991 + 1) - 1", String.fromInt maxInt )
            , ( "(-9007199254740991 - 1) + 1", String.fromInt -maxInt )
            ]
                ++ X.live

        bad i ( expr, _ ) =
            "bad" ++ String.fromInt i ++ " = " ++ expr

        declarations =
            S.source "Subjects" ("import Domain\n" ++ String.join "\n" (List.indexedMap bad failures))

        stuck values =
            let
                keys =
                    List.indexedMap (\i _ -> "Subjects.bad" ++ String.fromInt i) failures
            in
            IO.check "Partial or overflowing values must remain stuck in Check.reduce"
                (Dict.keys values == List.sort keys && List.all (\v -> E.encode 0 v == "null") (Dict.values values))

        claims i ( expr, answer ) =
            let
                emit relation =
                    let
                        name =
                            relation ++ String.fromInt i
                    in
                    ( name, name ++ " = claim (" ++ relation ++ " (" ++ expr ++ ") (" ++ answer ++ ")) (compute 32)" )
            in
            List.map emit [ "equal", "evaluates" ]

        blocked =
            List.concat (List.indexedMap claims failures)

        source =
            S.source "Blocked" ("import Domain\nimport Proof exposing (..)\n" ++ String.join "\n" (List.map Tuple.second blocked))

        rejected term =
            S.expectSourceError ctx
                [ "float", "unsupported", "glsl" ]
                [ S.source "Unsupported" ("import Proof exposing (..)\nbad = claim (equal (" ++ term ++ ") (" ++ term ++ ")) refl") ]
    in
    IO.all
        [ S.check ctx [ wrong, subjects, domain ] |> andThen (S.expectRows [] [ "wrong" ])
        , reduce ctx dir [ declarations, domain ] |> andThen stuck
        , S.check ctx [ source, domain ] |> andThen (S.expectRows [] (List.map Tuple.first blocked))
        , IO.each rejected [ "0.0", "-0.0", "0.5", "0 / 0", "1 / 0", "[glsl|void main(){gl_Position=vec4(1.0);}|]" ]
        ]


specialization : Context -> ( String, String -> String ) -> Task ()
specialization ctx ( signature, expression ) =
    let
        statement n =
            "claim (equal " ++ expression n ++ " " ++ n ++ ")"

        instance n =
            [ S.source "Instance"
                ("import Proof exposing (Proof, claim, equal, refl, use)\nimport Domain\n"
                    ++ signature
                    ++ "p n = "
                    ++ statement "n"
                    ++ " refl\n"
                    ++ "specialized = "
                    ++ statement n
                    ++ " (use (p "
                    ++ n
                    ++ "))"
                )
            , domain
            ]
    in
    checkBoundary ctx instance |> IO.label (expression "n")


operand : Context -> String -> (String -> String) -> Task ()
operand ctx parameter witness =
    let
        instance n =
            let
                x =
                    witness n
            in
            [ S.proof
                ("p : Int -> Proof\np n = claim (equal ((n + 2) - 2) n) omega\n"
                    ++ "specialized "
                    ++ parameter
                    ++ " = claim (equal (("
                    ++ x
                    ++ " + 2) - 2) "
                    ++ x
                    ++ ") (use (p "
                    ++ x
                    ++ "))"
                )
            ]
    in
    checkBoundary ctx instance |> IO.label (witness "n")


checkBoundary : Context -> (String -> List Source) -> Task ()
checkBoundary ctx instance =
    let
        safe =
            String.fromInt (maxInt - 2)

        unsafe =
            String.fromInt maxInt

        rejected report =
            let
                check row =
                    IO.check ("Expected arithmetic rejection. " ++ row.message)
                        (String.contains "Unsafe arithmetic" row.message || String.contains "NForAllElim" row.message)
            in
            S.expectRows [ "p" ] [ "specialized" ] report
                |> andThen (\_ -> S.find "specialized" report.results)
                |> andThen check

        change rows =
            S.encode (S.bundle (instance safe) rows)
                |> E.encode 0
                |> String.replace safe unsafe
                |> IO.json S.bundleDecoder
                |> andThen
                    (\data ->
                        if data.files == instance unsafe then
                            S.replay ctx data |> andThen rejected

                        else
                            Failed "Specialization mutation changed unrelated source"
                    )
    in
    S.roundTrip ctx (instance safe)
        |> andThen (\rows -> IO.all [ S.check ctx (instance unsafe) |> andThen rejected, change rows ])


successor : Context -> String -> Task ()
successor ctx dir =
    let
        theorem annotation =
            S.source "Successor"
                ("import Proof exposing (Proof, claim, equal, omega, when)\n"
                    ++ annotation
                    ++ "succ n = when (0 < n) (claim (equal (1 <= n) True) omega)"
                )

        fraction =
            S.source "Fraction" "import Successor\nexample = Successor.succ 0.5"

        accepts source expected =
            S.write dir [ source, fraction ]
                |> andThen (\_ -> IO.compile dir fraction.path "/dev/null")
                |> andThen (\_ -> expected)

        annotated =
            theorem "succ : number -> Proof\n"

        inferred =
            theorem ""

        integer =
            theorem "succ : Int -> Proof\n"

        rejected report =
            S.expectRows [] [ "succ" ] report
                |> andThen (\_ -> S.find "succ" report.results)
                |> andThen (\row -> IO.check "Lost the inferred number constraint" (String.contains "number" row.goal && String.contains "NForAllIntro" row.message))
    in
    IO.all
        [ accepts annotated (S.expectSourceError ctx [ "unsupported.polymorphic numeric domain number" ] [ annotated ])
        , accepts inferred (S.check ctx [ inferred ] |> andThen rejected)
        , S.write dir [ integer ]
        , IO.compile dir integer.path "/dev/null"
        , S.roundTrip ctx [ integer ] |> IO.map (always ())
        ]


fractional : Context -> String -> Task ()
fractional ctx dir =
    let
        laws annotated =
            let
                signature name args =
                    if annotated then
                        name ++ " : " ++ String.repeat args "Int -> " ++ "Proof\n"

                    else
                        ""
            in
            S.source "Laws"
                ("import Proof exposing (Proof, claim, equal, omega, refl)\n"
                    ++ signature "cancel" 1
                    ++ "cancel n = claim (equal ((n + 2) - 2) n) omega\n"
                    ++ signature "undo" 1
                    ++ "undo n = claim (equal ((n - 2) + 2) n) omega\n"
                    ++ signature "lambda" 1
                    ++ "lambda n = claim (equal "
                    ++ X.viaLambda "n"
                    ++ " n) refl\n"
                    ++ signature "binding" 1
                    ++ "binding n = claim (equal "
                    ++ X.viaLet "n"
                    ++ " n) refl\n"
                    ++ signature "assoc" 3
                    ++ "assoc x y z = claim (equal ((x + y) + z) (x + (y + z))) omega\n"
                    ++ signature "combine" 2
                    ++ "combine a b = claim (equal (1 + ((b + a) - 1)) (a + b)) omega"
                )

        consumer =
            S.source "Fractional" "import Laws\nexample = [ Laws.cancel 0.1, Laws.undo 0.1, Laws.lambda 0.1, Laws.binding 0.1, Laws.assoc 0.1 0.2 0.3, Laws.combine 0.1 0 ]"

        rejected report =
            S.expectRows [] [ "cancel", "undo", "lambda", "binding", "assoc", "combine" ] report
                |> andThen (\_ -> IO.check (S.details report) (List.all (\row -> String.contains "number" row.goal && String.contains "NForAllIntro" row.message) report.results))
    in
    IO.all
        [ S.write dir [ laws False, consumer ]
        , IO.compile dir consumer.path "/dev/null"
        , S.check ctx [ laws False ] |> andThen rejected
        , S.write dir [ laws True ]
        , IO.compile dir "Laws.elm" "/dev/null"
        , S.roundTrip ctx [ laws True ] |> IO.map (always ())
        ]


semantics : Context -> Options -> String -> Task ()
semantics ctx opts dir =
    let
        expressions =
            X.cases opts.seed opts.runs

        subjects =
            X.subjects expressions

        count =
            List.length expressions
    in
    IO.all
        [ IO.check "Incomplete generator" (count == 46 + opts.runs * 9)
        , S.write dir [ domain, subjects, X.oracle expressions ]
        , IO.compile dir "Oracle.elm" "oracle.js"
        , IO.compile ctx.tests "Reduction.elm" (dir ++ "/reducer.js")
        , compare ctx dir expressions subjects
        , partial ctx dir
        , TargetProbes.stock ctx dir
        , unsupported ctx dir subjects
        , fractional ctx dir
        , IO.each (specialization ctx) X.cancellations
        , operand ctx "n" (\n -> "(always " ++ n ++ " (n // 1))")
        , operand ctx "b" (\n -> "(if b then " ++ n ++ " else 0)")
        , successor ctx dir
        , IO.log ("Stock runtime, Check.reduce, computation, evaluation and replay agree on " ++ String.fromInt count ++ " expressions. Partial and unsupported controls rejected.")
        ]


run : Context -> List String -> Task ()
run ctx args =
    let
        suite opts dir =
            IO.all
                [ IO.log ("Differential seed " ++ String.fromInt opts.seed ++ ", " ++ String.fromInt opts.runs ++ " rounds")
                , project ctx dir
                , semantics ctx opts dir
                , Frontend.run ctx dir opts.seed opts.runs
                , Frontend.proofInterface ctx dir
                ]
    in
    options args |> IO.fromResult |> andThen (\opts -> IO.temporary (ctx.work ++ "/diff-") (suite opts))
