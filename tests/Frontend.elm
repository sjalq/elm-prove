module Frontend exposing (proofInterface, run)

{-| Stock Elm must accept each valid project and reject the matching
invalid one in the intended source file. Prove and replay the positive
cases with different file orderings.
-}

import Generator exposing (generate, index, pick, shuffle)
import IO exposing (Context, Task(..), andThen)
import Projects
import Scenario as S exposing (Source)


type alias Inputs =
    { lib : String
    , suffix : String
    , alias : String
    , label : String
    , fn : String
    , n : String
    , read : String
    , valid : String
    }


inputs : Int -> Int -> ( Inputs, Int )
inputs i seed =
    let
        suffix =
            String.fromInt i

        ( prefix, s1 ) =
            pick "Api" [ "B", "Library" ] seed

        alias =
            prefix ++ suffix

        ( field, s2 ) =
            index 100 s1

        label =
            "item" ++ String.fromInt field

        ( name, s3 ) =
            index 100 s2

        fn =
            "read" ++ String.fromInt name

        ( number, s4 ) =
            index 200 s3

        n =
            String.fromInt number

        ( read, s5 ) =
            pick fn [ alias ++ "." ++ fn ] s4

        record =
            "{ " ++ label ++ " = " ++ n ++ " }"

        ( valid, s6 ) =
            pick (read ++ " " ++ record)
                [ read ++ " (" ++ alias ++ ".Wrapped " ++ n ++ ")"
                , "case Pick " ++ n ++ " of\n        Empty -> 0\n        Pick x -> x"
                , "let\n        unwrap : Wrapped Int -> Int\n        unwrap x = " ++ read ++ " x\n    in\n    unwrap " ++ record
                , "((\\f -> f " ++ record ++ ") " ++ read ++ ")"
                ]
                s5
    in
    ( Inputs ("Box" ++ suffix) suffix alias label fn n read valid, s6 )


type alias Pair =
    { kind : String
    , valid : String
    , invalid : String
    , header : String
    , extra : List Source
    }


imports : Inputs -> String
imports p =
    "import " ++ p.lib ++ " as " ++ p.alias ++ " exposing (Choice(..), Wrapped, " ++ p.fn ++ ")"


pairs : Inputs -> List Pair
pairs p =
    let
        n =
            p.n

        read =
            p.read

        pair kind good bad =
            Pair kind good bad (imports p) []

        invalid kind =
            pair kind p.valid

        other =
            "Other" ++ p.suffix

        row fields =
            "get { " ++ fields ++ " }\n\ntype alias WithX r = { r | x : Int }\nget : WithX { y : Bool } -> Int\nget r = r.x"
    in
    [ invalid "hidden member" (p.alias ++ ".hidden")
    , invalid "bad argument" (read ++ " { " ++ p.label ++ " = False }")
    , invalid "missing field" (read ++ " { other = " ++ n ++ " }")
    , invalid "constructor arity" "case Empty of\n        Empty -> 0\n        Pick -> 1"
    , Pair "ambiguous imports"
        p.valid
        (p.fn ++ " { " ++ p.label ++ " = " ++ n ++ " }")
        (imports p ++ "\nimport " ++ other ++ " exposing (" ++ p.fn ++ ")")
        [ S.source other (p.fn ++ " box = box." ++ p.label) ]
    , invalid "unbound name" (p.alias ++ ".missing")
    , invalid "non-exhaustive case" ("case Pick " ++ n ++ " of\n        Pick x -> x")
    , invalid "shadowing" ("((\\x -> (\\x -> x) x) " ++ n ++ ")")
    , invalid "invalid annotation" ("let\n        bad : Bool\n        bad = " ++ n ++ "\n    in\n    if bad then 0 else 1")
    , invalid "wrong type arguments" ("let\n        bad : Wrapped Int Bool\n        bad = { " ++ p.label ++ " = " ++ n ++ " }\n    in\n    " ++ read ++ " bad")
    , invalid "duplicate declaration" (n ++ "\n\nanswer = 4")
    , Pair "private import" p.valid "hidden" ("import " ++ p.lib ++ " exposing (hidden)") []
    , pair "True arity" ("case True of\n        True -> " ++ n ++ "\n        False -> 0") "case True of\n        True _ -> 1\n        False -> 0"
    , pair "False arity" ("case False of\n        True -> 0\n        False -> " ++ n) "case False of\n        True -> 1\n        False _ -> 0"
    , pair "redundant Boolean" ("case True of\n        True -> " ++ n ++ "\n        _ -> 0") "case True of\n        _ -> 0\n        True -> 1"
    , pair "redundant constructor"
        ("case Empty of\n        Pick 2 -> 1\n        Pick _ -> 0\n        Empty -> " ++ n)
        "case Empty of\n        Pick _ -> 0\n        Pick 2 -> 1\n        Empty -> 2"
    , pair "completed nested cases"
        ("case Just True of\n        Just True -> " ++ n ++ "\n        Just False -> 0\n        Nothing -> 3")
        "case Just True of\n        Just True -> 1\n        Just False -> 0\n        Just _ -> 2\n        Nothing -> 3"
    , pair "top-level shadowing" ("take " ++ n ++ "\n\nx = 1\ntake y = y") "take 2\n\nx = 1\ntake x = x"
    , pair "direct cycle" (n ++ "\n\ndelayed : Int -> Int\ndelayed = \\x -> delayed x") "answer"
    , pair "mutual cycle" ("other\n\nother : Int\nother = " ++ n) "other\n\nother : Int\nother = answer"
    , pair "row argument" (row ("x = " ++ n ++ ", y = True")) (row "x = 1")
    , Pair "private pair" ("Tuple.first (" ++ n ++ ", 2)") "Tuple.first (Pair.Pair 1 2)" "import Pair" []
    , Pair "private triple" ("case (" ++ n ++ ", 2, 3) of\n        (a, _, _) -> a") "case Triple.Triple 1 2 3 of\n        (a, _, _) -> a" "import Triple" []
    ]
        ++ scopePairs p


scopePairs : Inputs -> List Pair
scopePairs p =
    let
        n =
            p.n

        pair kind good bad =
            Pair kind good bad (imports p) []

        row =
            "{ x = " ++ n ++ ", y = True }"

        alias =
            "\n\ntype alias WithX r = { r | x : Int }"

        shared rest =
            "get " ++ row ++ " " ++ rest ++ alias ++ "\nget : WithX r -> r -> Int\nget obj rest = obj.x"

        reverse rest =
            "get " ++ rest ++ " " ++ row ++ alias ++ "\nget : r -> WithX r -> Int\nget rest obj = obj.x"

        wrapped rest =
            "case WrappedRow "
                ++ row
                ++ " "
                ++ rest
                ++ " of\n        WrappedRow obj _ -> obj.x"
                ++ alias
                ++ "\ntype Holder r = WrappedRow (WithX r) r"

        correlate kind sample =
            pair kind (sample "{ y = True }") (sample "False")

        sibling order param =
            let
                fn =
                    "first " ++ param ++ " = " ++ param

                val =
                    "second = " ++ n

                decls =
                    if order then
                        [ fn, val ]

                    else
                        [ val, fn ]
            in
            "let\n        " ++ String.join "\n        " decls ++ "\n    in\n    first second"

        recursive result arg =
            "run "
                ++ n
                ++ "\n\nrun n =\n    let\n        go : Int -> Int\n        go x = if True then "
                ++ result
                ++ " else go "
                ++ arg
                ++ "\n    in\n    go n"

        linked kind result =
            pair kind (recursive result "x") (recursive result "True")
    in
    [ correlate "shared record row" shared
    , pair "ordinary argument before row" (reverse "{ y = True }") (reverse "{ y = 0 }")
    , correlate "constructor shares a row with a field" wrapped
    , pair "sibling shadowing" (sibling True "x") (sibling True "second")
    , pair "reordered sibling shadowing" (sibling False "x") (sibling False "second")
    , pair "self shadowing" ("let f x = x in f " ++ n) "let f f = f in f 1"
    , pair "unused alias parameter" (n ++ "\n\ntype Phantom a = Phantom") (n ++ "\n\ntype alias Unused a = Int")
    , linked "recursive annotation" n
    , linked "capturing recursive annotation" "n"
    , pair "unannotated recursive group" (n ++ "\n\nf x = g x\ng x = f x") (n ++ "\n\nf x = if x then 0 else g 0\ng y = f y")
    ]


type alias Project =
    { valid : Bool, kind : String, client : String, main : String, files : List Source }


projects : Int -> Int -> ( List Project, Int )
projects i seed =
    let
        ( p, state ) =
            inputs i seed

        library =
            S.exposed p.lib
                ("Wrapped, Choice(..), " ++ p.fn)
                ("\ntype alias Wrapped a = { "
                    ++ p.label
                    ++ " : a }\ntype Choice = Pick Int | Empty\n\n"
                    ++ p.fn
                    ++ " : Wrapped Int -> Int\n"
                    ++ p.fn
                    ++ " box = box."
                    ++ p.label
                    ++ "\n\nhidden = "
                    ++ p.n
                    ++ "\n"
                )

        make valid kind suffix header body extras initial =
            let
                name =
                    "Client" ++ p.suffix ++ suffix

                main =
                    "Test" ++ name

                app =
                    S.source name (header ++ "\n\nanswer : Int\nanswer =\n    " ++ body)

                test =
                    S.source main ("import " ++ name ++ "\nimport Proof exposing (claim, equal, refl)\n\nprop = claim (equal " ++ name ++ ".answer " ++ p.n ++ ") refl")
            in
            shuffle (test :: app :: library :: extras) initial |> Tuple.mapFirst (Project valid kind name main)

        candidates =
            pairs p
    in
    case List.drop (modBy (List.length candidates) i) candidates of
        pair :: _ ->
            let
                ( good, after ) =
                    make True pair.kind "Valid" (imports p) pair.valid [] state

                ( bad, next ) =
                    make False pair.kind "Invalid" pair.header pair.invalid pair.extra after
            in
            ( [ good, bad ], next )

        [] ->
            ( [], state )


verify : Context -> String -> Project -> Task ()
verify ctx dir sample =
    let
        path =
            sample.main ++ ".elm"

        stock =
            if sample.valid then
                IO.compile dir path "/dev/null"

            else
                Projects.compileError dir path
                    |> andThen
                        (List.any (\error -> String.endsWith ("/" ++ sample.client ++ ".elm") error.path && not (List.isEmpty error.problems))
                            >> IO.check ("Expected a compiler error in " ++ sample.client)
                        )

        prover report =
            if sample.valid then
                S.expectRows [ "prop" ] [] report
                    |> andThen (\_ -> S.roundTrip ctx (List.reverse sample.files))
                    |> andThen (\rows -> IO.check "Missing proof after reordering" (List.map .name rows == [ "prop" ] && List.all S.verified rows))

            else
                IO.check ("Stock rejection must be a source error. " ++ S.details report) (not report.ok && not (List.isEmpty report.errors))
    in
    S.write dir sample.files
        |> andThen (\_ -> stock)
        |> andThen (\_ -> S.check ctx sample.files)
        |> andThen prover
        |> IO.label (sample.main ++ " (" ++ sample.kind ++ ")")


run : Context -> String -> Int -> Int -> Task ()
run ctx dir seed runs =
    let
        count =
            max runs (List.length (pairs (Tuple.first (inputs 0 seed))))

        samples =
            List.concat (generate seed count projects)
    in
    IO.all
        [ IO.check "Incomplete frontend generator" (List.length samples == count * 2)
        , IO.each (verify ctx dir) samples
        , IO.log ("Stock compiler and prover agree on " ++ String.fromInt (List.length samples) ++ " generated multi-module projects.")
        ]


proofInterface : Context -> String -> Task ()
proofInterface ctx dir =
    let
        client =
            S.source "Client" "import Proof\nok = Proof.claim (Proof.equal 1 1) Proof.refl"

        trivial =
            S.source "Client" "import Proof\nok = Proof.trivial"

        portWithoutPorts =
            { trivial | content = "port " ++ trivial.content }

        stock app expected =
            case expected of
                Nothing ->
                    IO.compile dir app.path "/dev/null"

                Just ( name, title ) ->
                    let
                        relevant d =
                            d.moduleName == name && List.any (.title >> (==) title) d.problems
                    in
                    Projects.compileError dir app.path |> andThen (List.any relevant >> IO.check ("Missing " ++ title ++ " in " ++ name))

        check source =
            let
                library =
                    Source "Proof.elm" source

                change app label text diagnostic =
                    let
                        files =
                            [ { library | content = text }, app ]
                    in
                    IO.all
                        [ IO.check "Ineffective library mutation" (text /= source)
                        , S.write dir files
                        , stock app diagnostic
                        , S.expectSourceError ctx [ "exports, types and signatures" ] files
                        ]
                        |> IO.label label

                alter ( before, after, expected ) =
                    change client before (String.replace before after source) expected
            in
            IO.all
                [ S.write dir [ library, client ]
                , stock client Nothing
                , S.roundTrip ctx [ library, client ] |> IO.map (always ())
                , S.write dir [ portWithoutPorts ]
                , stock portWithoutPorts (Just ( "Client", "NO PORTS" ))
                , S.expectSourceError ctx [ "Unsupported port module" ] [ portWithoutPorts ]
                , IO.each alter
                    [ ( "    , equal\n", "", Just ( "Client", "NAMING ERROR" ) )
                    , ( "equal : a -> a -> Prop", "equal : Bool -> Bool -> Prop", Just ( "Client", "TYPE MISMATCH" ) )
                    , ( "    ( Proof\n", "    ( Proof(..)\n", Nothing )
                    , ( "type Steps\n    = Steps", "type Steps\n    = Steps | Unsupported", Nothing )
                    , ( "equal _ _ =\n    Prop", "equal _ _ =\n    False", Just ( "Proof", "TYPE MISMATCH" ) )
                    ]
                , change trivial "private proof hidden by library erasure" (source ++ "\n\nhidden : Proof\nhidden = claim false todo\n") Nothing
                , IO.log "Reserved library accepted intact. Rejected all six interface, body and inventory mutations."
                ]
    in
    IO.read (ctx.root ++ "/library/src/Proof.elm") |> andThen check
