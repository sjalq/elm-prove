module WorkerCases exposing (cases)

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit as J exposing (Key(..), tagged)
import Scenario as S exposing (Row, proof, proofWith, source)
import Set


cases : Context -> List ( String, Task () )
cases ctx =
    [ ( "local annotations constrain both source and replay terms", localAnnotations ctx )
    , ( "the worker rejects malformed typed fields before checking any proof", malformed ctx )
    , ( "checked boundary arithmetic and stable record values"
      , S.check ctx [ proof boundary ]
            |> andThen (S.expectRows [ "cancel", "safe", "bounded", "ordered", "record", "negative", "wrapped", "zeroQuotient" ] [ "specialized", "indirect", "zero" ])
      )
    , ( "only exploratory rewrites may discard a failed simplification probe", explicit ctx )
    , ( "generation stops doubling a shared constructor at the checked term ceiling", doubling ctx )
    , ( "a single compute node expands thousands of indexed steps and replays exactly", computation ctx )
    , ( "a long list survives totality analysis and flat certificate transport", largeList ctx )
    , ( "long forward dependencies are admitted before their callers", forward ctx )
    , ( "importing two preceding lemmas contributes each ancestor once", ancestors ctx )
    , ( "strict field reduction retains the untouched suffix of an 800-field record", wide ctx )
    , ( "8000 independent results retain source order, including failures", many ctx )
    ]


localAnnotations : Context -> Task ()
localAnnotations ctx =
    let
        template =
            """
local =
    claim
        (equal
            (let
                v : $annotation
                v = 1
             in
             v
            ) 1)
        refl
"""

        statement annotation =
            proof (String.replace "$annotation" annotation template)

        files =
            [ statement "Int" ]

        change rows =
            let
                data =
                    S.bundle files rows

                locate path name _ found =
                    if name == "ELet" then
                        (path ++ [ Field "signature", Field "name" ]) :: found

                    else
                        found
            in
            case data.certificates of
                [ entry ] ->
                    let
                        inspect nodes =
                            let
                                paths =
                                    List.indexedMap
                                        (\i node ->
                                            if J.tag node == "NCompute" then
                                                J.objects (\path -> locate ([ Field "nodes", Index i ] ++ path)) node []

                                            else
                                                []
                                        )
                                        nodes
                                        |> List.concat
                            in
                            case paths of
                                [ path ] ->
                                    IO.all
                                        [ J.at path D.string entry.certificate |> andThen (\t -> IO.check "Erased local annotation" (t == "Int"))
                                        , J.replace path (E.string "Bool") entry.certificate
                                            |> andThen (\bad -> S.replay ctx { data | certificates = [ { entry | certificate = bad } ] })
                                            |> andThen (\r -> IO.check "Accepted a changed local type" (not r.ok))
                                        ]

                                _ ->
                                    Failed "Expected one annotated let in NCompute"
                    in
                    J.at [ Field "nodes" ] (D.list D.value) entry.certificate |> andThen inspect

                _ ->
                    Failed "Expected one local annotation certificate"
    in
    IO.all
        [ IO.each (\sort -> S.expectSourceError ctx [ "local signature" ] [ statement sort ]) [ "Bool", "Unknown" ]
        , S.roundTrip ctx files |> andThen change
        ]


malformed : Context -> Task ()
malformed ctx =
    let
        files =
            [ proof "good = trivial" ]

        rejected r =
            IO.check ("Expected decoder failure. " ++ S.details r)
                (not r.ok && List.isEmpty r.results && String.contains "Invalid CLI request JSON" (String.join " " r.errors))

        exercise rows =
            let
                data =
                    S.encode (S.bundle files rows)

                badFlag key =
                    IO.decode (D.keyValuePairs D.value) data
                        |> andThen (\fields -> IO.each (\cmd -> S.request ctx cmd (( key, E.string "yes" ) :: fields) |> andThen rejected) [ "check", "self-check", "replay" ])

                insert expected node =
                    let
                        prepend =
                            IO.decode (D.list D.value) >> IO.map (\nodes -> E.list identity (node :: nodes))

                        inspect r =
                            if expected then
                                S.expectRows [ "good" ] [] r

                            else
                                rejected r
                    in
                    J.edit [ Field "certificates", Index 0, Field "certificate", Field "nodes" ] prepend data
                        |> andThen (IO.decode S.bundleDecoder)
                        |> andThen (S.replay ctx)
                        |> andThen inspect
                        |> IO.label (E.encode 0 node)

                int n =
                    tagged "EInt" [ ( "n", n ) ]

                char c =
                    tagged "EChar" [ ( "c", c ) ]

                str s =
                    tagged "EString" [ ( "s", s ) ]

                refl ok term =
                    insert ok (tagged "NRefl" [ ( "e", term ) ])

                arm pattern n =
                    E.object [ ( "p", pattern ), ( "b", int (E.int n) ) ]

                match pattern =
                    tagged "ECase" [ ( "s", char (E.string "x") ), ( "arms", E.list identity [ arm pattern 1, arm (tagged "PWild" []) 2 ] ) ]

                matchStr pattern =
                    tagged "ECase" [ ( "s", str (E.string "x") ), ( "arms", E.list identity [ arm pattern 1, arm (tagged "PWild" []) 2 ] ) ]

                fuel n =
                    IO.each (\( fl, fr ) -> insert False (tagged "NCompute" [ ( "fl", fl ), ( "fr", fr ), ( "l", int (E.int 3) ), ( "r", int (E.int 3) ) ])) [ ( n, E.int 0 ), ( E.int 0, n ) ]

                invalidInt n =
                    IO.all [ refl False (int n), refl False (match (tagged "PInt" [ ( "n", n ) ])) ]

                scalar ok c =
                    IO.all [ refl ok (char c), refl ok (match (tagged "PChar" [ ( "c", c ) ])) ]

                text ok s =
                    IO.all [ refl ok (str s), refl ok (matchStr (tagged "PString" [ ( "s", s ) ])) ]
            in
            IO.all
                [ IO.each badFlag [ "requireSpec", "includeCertificates" ]
                , IO.each fuel [ E.float 1.0e20, E.int 65537, E.int -1, E.float 1.1 ]
                , IO.each invalidInt [ E.float 1.0e20, E.float 9007199254740992.0, E.float -1.0e21 ]
                , IO.each (\s -> IO.json D.value ("\"" ++ s ++ "\"") |> andThen (scalar False))
                    [ "", "\\ud800", "\\udfff", "\\ud800a", "ab", "a\\udfff", "\\ud800\\ud800" ]
                , IO.each (E.string >> scalar True) [ "λ", "😄" ]
                , IO.each (\s -> IO.json D.value ("\"" ++ s ++ "\"") |> andThen (text False))
                    [ "\\ud800", "\\udfff", "a\\ud800b", "\\udc00\\ud800" ]
                , IO.each (E.string >> text True) [ "", "λ", "😄", "a😄b" ]
                , S.expectSourceError ctx [ "Unicode" ] [ proof "bad = claim (equal (String.fromChar '\\u{D800}') (String.fromChar '\\u{D800}')) refl" ]
                , S.expectSourceError ctx [ "Unicode" ] [ proof "bad = claim (equal \"\\u{DFFF}\" \"\\u{DFFF}\") refl" ]
                , S.roundTrip ctx [ proof "ok = claim (equal \"\\u{1F600}\" \"\\u{1F600}\") refl" ] |> IO.map (always ())
                ]
    in
    S.roundTrip ctx files |> andThen exercise


boundary : String
boundary =
    """
cancel : Int -> Proof
cancel x = claim (equal ((x + 2) - 2) x) omega
specialized = claim (equal ((9007199254740991 + 2) - 2) 9007199254740991) (use (cancel 9007199254740991))
safe = claim (equal ((9007199254740989 + 2) - 2) 9007199254740989) (use (cancel 9007199254740989))
indirect = claim (equal ((identity 9007199254740991 + 2) - 2) (identity 9007199254740991)) refl
bounded = claim (equal (List.map (modBy 3) [8]) [2]) (compute 50)
zero = claim (equal ((\\_ -> 0) (List.map (modBy 0) [8])) 0) refl
ordered = claim (evaluates ({ a = 1, z = True } == { z = True, a = 1 }) True) refl
record = claim (evaluates (identity { z = True, a = 1 }) { z = True, a = 1 }) refl
negative = claim (evaluates (-2147483649 // 2) -1073741824) refl
wrapped = claim (evaluates (2147483648 // 1) -2147483648) refl
zeroQuotient = claim (evaluates (1 // -2147483649) 0) refl
"""


explicit : Context -> Task ()
explicit ctx =
    let
        goal =
            "(equal (if b then True else modBy 0 1 == modBy 0 1) True)"

        use =
            "two = claim (equal 2 2) refl\nexplicit b = when b (claim " ++ goal ++ " (rewrite two refl))"
    in
    IO.all
        [ S.roundTrip ctx [ proof ("ok b = when b (assume (equal 2 2) (claim " ++ goal ++ " refl))") ] |> IO.map (always ())
        , S.check ctx [ proof use ]
            |> andThen
                (\r ->
                    IO.all
                        [ S.expectRows [ "two" ] [ "explicit" ] r
                        , S.find "explicit" r.results |> andThen (\row -> IO.check row.message (String.contains "NIntAxiom" row.message))
                        ]
                )
        ]


doubling : Context -> Task ()
doubling ctx =
    let
        tree n =
            String.repeat n "(Trees.dup " ++ "Trees.Leaf" ++ String.repeat n ")"

        app =
            source "Trees" "type Tree = Leaf | Fork Tree Tree\ndup t = Fork t t\ndiscard t = 0"

        claim name n =
            name ++ " = claim (equal (Trees.discard " ++ tree n ++ ") 0) (compute 40)"
    in
    S.check ctx [ app, proofWith "import Trees" (claim "small" 8 ++ "\n" ++ claim "large" 32) ]
        |> andThen (\r -> IO.all [ S.expectRows [ "small" ] [ "large" ] r, S.find "large" r.results |> andThen (\row -> IO.check row.message (String.contains "budget" row.message)) ])


certificate : String -> List Row -> (Row -> E.Value -> Task ()) -> Task ()
certificate name rows inspect =
    let
        verify row =
            case row.certificate of
                Just cert ->
                    inspect row cert

                Nothing ->
                    Failed ("Missing certificate for " ++ name)
    in
    S.find name rows |> andThen verify


computation : Context -> Task ()
computation ctx =
    let
        claims =
            """
term n = terminatesBy (Count.down n) n
long = claim (equal (Count.down 1200) 0) (compute 6400)
evaluation = claim (evaluates (Count.down 10000) 0) (compute 60000)
"""

        inspect rows =
            IO.all
                [ S.find "long" rows |> andThen (\row -> IO.check "Lost compressed compute trace" (row.nodeCount == 1 && row.specStepCount > 9000))
                , certificate "evaluation"
                    rows
                    (\_ cert ->
                        J.at [ Field "nodes" ] (D.list (D.field "tag" D.string)) cert
                            |> andThen (\tags -> IO.check "Expected one raw step for each transition" (List.length (List.filter ((==) "NStepRaw") tags) == 4 * 10000 + 3))
                    )
                ]
    in
    S.roundTrip ctx [ source "Count" "down : Int -> Int\ndown n = if n <= 0 then 0 else down (n - 1)", proofWith "import Count" claims ] |> andThen inspect


largeList : Context -> Task ()
largeList ctx =
    let
        list =
            "[" ++ String.join "," (List.repeat 2048 "0") ++ "]"

        name i =
            "f" ++ String.fromInt i

        fn i =
            name i ++ " x = " ++ name (i - 1) ++ " (" ++ name (i - 2) ++ " x)"

        graph =
            String.join "\n" ("f0 x = x" :: "f1 x = x" :: List.map fn (List.range 2 49))

        app =
            source "Graph" (graph ++ "\nbig = " ++ list ++ "\nrecursive left =\n    case left of\n        [] -> " ++ list ++ "\n        _ :: rest -> recursive rest")

        inspect row cert =
            J.at [ Field "goal", Field "a" ] (D.map2 Tuple.pair (D.field "tag" D.string) (D.field "items" (D.list D.value))) cert
                |> andThen (\( tag, items ) -> IO.check "Lost flat list encoding" (row.nodeCount == 1 && tag == "EList" && List.length items == 2048))
    in
    S.roundTrip ctx [ app, proof ("same = claim (equal " ++ list ++ " " ++ list ++ ") refl") ]
        |> andThen (\rows -> certificate "same" rows inspect)


forward : Context -> Task ()
forward ctx =
    let
        fn i =
            "f" ++ String.fromInt i ++ " x = f" ++ String.fromInt (i + 1) ++ " x"

        chain =
            String.join "\n" (List.map fn (List.range 0 1499) ++ [ "f1500 x = x" ])
    in
    S.roundTrip ctx [ source "Chain" chain, proofWith "import Chain" "deep b = claim (equal ((\\_ -> True) (if b then Chain.f0 0 else 0)) True) refl" ]
        |> IO.map (always ())


ancestors : Context -> Task ()
ancestors ctx =
    let
        name i =
            "p" ++ String.fromInt i

        line i =
            name i ++ " = claim (equal 1 1) (rewrite " ++ name (i - 1) ++ " (rewrite " ++ name (i - 2) ++ " refl))"

        lines =
            "p0 = claim (equal 1 1) refl" :: "p1 = claim (equal 1 1) refl" :: List.map line (List.range 2 29)

        inspect rows =
            let
                check i =
                    certificate (name i) rows <|
                        \row cert ->
                            J.at [ Field "nodes" ] (D.list (D.field "tag" D.string)) cert
                                |> andThen
                                    (\tags ->
                                        IO.all
                                            [ IO.check ("Duplicated ancestors in " ++ row.name) (List.length tags == row.nodeCount && row.nodeCount <= 6 * (i + 1))
                                            , IO.check ("Missing rewrite in " ++ row.name) (i < 2 || List.member "NSubst" tags)
                                            ]
                                    )
            in
            IO.check "Missing ancestor proofs" (List.length rows == List.length lines)
                |> andThen (\_ -> IO.each check (List.range 0 (List.length lines - 1)))
    in
    S.roundTrip ctx [ proof (String.join "\n" lines) ] |> andThen inspect


wide : Context -> Task ()
wide ctx =
    let
        field prefix i =
            "f" ++ String.padLeft 3 '0' (String.fromInt i) ++ " = " ++ prefix ++ String.fromInt i

        record prefix =
            "{ " ++ String.join ", " (List.map (field prefix) (List.range 0 799)) ++ " }"

        inspect row cert =
            J.at [ Field "nodes", Index 0, Field "fl" ] D.int cert
                |> andThen (\fuel -> IO.check "Lost a strict field transition" (row.nodeCount == 1 && fuel == 800))
    in
    S.roundTrip ctx [ proof ("wide = claim (equal " ++ record "identity " ++ " " ++ record "" ++ ") (compute 800)") ]
        |> andThen (\rows -> certificate "wide" rows inspect)


many : Context -> Task ()
many ctx =
    let
        names =
            List.map (\i -> "p" ++ String.fromInt i) (List.range 0 7999)

        bad =
            [ "p0", "p3981", "p7999" ]

        holes =
            Set.fromList bad

        line name =
            name
                ++ (if Set.member name holes then
                        " = claim Proof.false todo"

                    else
                        " = trivial"
                   )

        valid row =
            if row.passed then
                S.verified row && row.nodeCount == 1

            else
                String.contains "Proof.todo" row.message

        inspect result =
            IO.check "Lost source order or an expected failure"
                (List.isEmpty result.errors
                    && not result.ok
                    && List.map .name result.results
                    == names
                    && List.map .name (List.filter (not << .passed) result.results)
                    == bad
                    && List.all valid result.results
                )
    in
    S.check ctx [ proof (String.join "\n" (List.map line names)) ] |> andThen inspect
