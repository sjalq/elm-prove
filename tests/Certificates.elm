module Certificates exposing (run)

{-| Discover the certificate protocol from typed encoder calls. Each
required field must be removable from a real, accepted source proof,
with a decoder error naming that field.
-}

import CliCases as Cli
import Elm.Syntax.Expression exposing (Expression(..))
import Elm.Syntax.Node as Node
import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit as J exposing (Key(..), Path, tagged)
import Scenario as S exposing (Bundle, Entry, Report)
import Set exposing (Set)
import Syntax


shape : String -> List String -> String
shape tag fields =
    String.join "." (tag :: List.sort fields)


layouts : Context -> Task (Set String)
layouts ctx =
    let
        encoder fn =
            let
                impl =
                    Node.value fn.declaration

                name =
                    Node.value impl.name
            in
            if String.startsWith "encode" name && name /= "encodeReport" then
                Syntax.expressions impl.expression

            else
                []

        object expr =
            case Syntax.call expr of
                ( fn, [ fields ] ) ->
                    if Syntax.spelling fn == "object" then
                        Just fields

                    else
                        Nothing

                _ ->
                    Nothing

        literal node =
            case Node.value node of
                Literal text ->
                    Done text

                _ ->
                    Failed "Expected literal field name or constructor tag"

        field node =
            case Node.value node of
                TupledExpression [ key, value ] ->
                    literal key
                        |> andThen
                            (\k ->
                                if k == "tag" then
                                    case Syntax.call value of
                                        ( _, [ arg ] ) ->
                                            literal arg |> IO.map (Tuple.pair k)

                                        _ ->
                                            Failed "Non-literal tag encoding"

                                else
                                    Done ( k, "" )
                            )

                _ ->
                    Failed "Expected a field pair"

        layout fields =
            let
                keys =
                    List.map Tuple.first fields
            in
            case List.filter (Tuple.first >> (==) "tag") fields of
                [] ->
                    Done (Just (shape "record" keys))

                [ ( _, "FReach" ) ] ->
                    Done Nothing

                [ ( _, tag ) ] ->
                    Done (Just (shape tag keys))

                _ ->
                    Failed "Multiple constructor tags"

        inspect fields =
            case Node.value fields of
                ListExpr pairs ->
                    IO.collect field pairs |> andThen layout

                _ ->
                    Failed "Expected an explicit certificate object layout"

        required found =
            let
                expected =
                    Set.fromList (List.filterMap identity found)
            in
            if Set.member "NInduct.b.cv.idxs.tag.tn.vn" expected then
                Done expected

            else
                Failed "Induction layout not found in the encoder"
    in
    IO.read (ctx.root ++ "/src/Prover/Main.elm")
        |> andThen (Syntax.parse "Main" >> IO.fromResult)
        |> andThen (Syntax.functions >> List.concatMap encoder >> List.filterMap object >> IO.collect inspect)
        |> andThen required


type alias Sample =
    { path : Path, fields : List String, layout : String }


missingFields : Context -> E.Value -> Set String -> Task (Set String)
missingFields ctx data seen =
    let
        add path tag fields ( found, rev ) =
            let
                name =
                    shape tag fields
            in
            if Set.member name found then
                ( found, rev )

            else
                ( Set.insert name found, Sample path fields name :: rev )

        ( all, samples ) =
            J.objects add data ( seen, [] )

        test sample =
            let
                remove field =
                    let
                        named e =
                            String.startsWith "Invalid CLI request JSON:" e && String.contains ("field named `" ++ field ++ "`") e

                        verify report =
                            IO.check ("Expected a decoder rejection for " ++ sample.layout ++ "." ++ field)
                                (not report.ok && List.isEmpty report.results && List.any named report.errors)
                    in
                    J.drop sample.path field data
                        |> andThen (IO.decode (D.keyValuePairs D.value))
                        |> andThen (S.request ctx "replay")
                        |> andThen verify
            in
            IO.each remove sample.fields
    in
    IO.each test samples |> IO.map (always all)


exports : Context -> String -> ( List String, Int ) -> Set String -> Task (Set String)
exports ctx path ( command, count ) seen =
    let
        self =
            command == [ "self-check" ]

        exported =
            Cli.report 0 (Cli.command ctx ctx.root (command ++ [ "--spec", "--certificate", path, "--json" ]))

        replay status =
            Cli.report status (Cli.command ctx ctx.root [ "replay", path, "--spec", "--json" ])

        compare original actual =
            IO.check ("CLI replay disagrees with export for " ++ String.join " " command)
                (original.ok
                    && actual.ok
                    && List.length actual.results
                    == count
                    && S.metadata original.results
                    == S.metadata actual.results
                    && List.all S.verified actual.results
                )

        inventory entries =
            if self then
                case List.filter (.name >> (==) "CheckProof.acceptSound") entries of
                    [ entry ] ->
                        J.at [ Field "nodes" ] (D.list D.value) entry.certificate
                            |> andThen
                                (\nodes ->
                                    IO.check "Missing bootstrap induction or measure"
                                        (List.any (J.tag >> (==) "NInduct") nodes && List.any (.name >> (==) "CheckProof.ticksTerminate") entries)
                                )

                    _ ->
                        Failed "Missing acceptance theorem"

            else if command == [ "check", "examples/merge" ] then
                IO.check "Expected both termination certificates"
                    (List.length (List.filter (.name >> String.endsWith "Terminates") entries) == 2)

            else
                Done ()

        verify original exportedBundle data =
            let
                reject entries =
                    let
                        changed =
                            { data | certificates = entries }
                    in
                    if self then
                        S.replay ctx changed

                    else
                        IO.write path (E.encode 0 (S.encode changed)) |> andThen (\_ -> replay 1)
            in
            IO.all
                [ IO.check "Incorrect export count" (List.length data.certificates == count)
                , replay 0 |> andThen (compare original)
                , inventory data.certificates
                ]
                |> andThen (\_ -> missingFields ctx exportedBundle seen)
                |> andThen (\updated -> tamper reject data.certificates |> IO.map (always updated))

        inspect original raw =
            IO.decode S.bundleDecoder raw |> andThen (verify original raw)
    in
    exported
        |> andThen (\original -> IO.read path |> andThen (IO.json D.value) |> andThen (inspect original))
        |> IO.label (String.join " " command)


tamper : (List Entry -> Task Report) -> List Entry -> Task ()
tamper reject entries =
    case entries of
        [] ->
            Failed "Cannot corrupt empty inventory"

        first :: rest ->
            let
                check ( changed, reason ) =
                    reject changed
                        |> andThen
                            (\report ->
                                IO.check ("Expected rejection for " ++ reason)
                                    (not report.ok && List.any (String.toLower >> String.contains reason) report.errors)
                            )

                fake =
                    E.object [ ( "goal", tagged "FTrue" [] ), ( "nodes", E.list identity [ tagged "NTrueIntro" [] ] ) ]

                forged report =
                    case List.filter (S.fullName >> (==) first.name) report.results of
                        [ row ] ->
                            IO.check ("Forged source goal " ++ first.name)
                                (not report.ok
                                    && not row.passed
                                    && List.any (\s -> String.contains s (String.toLower row.message)) [ "goal", "source", "certificate", "termination obligation" ]
                                )

                        _ ->
                            Failed ("No rejection for " ++ first.name)
            in
            IO.all
                [ IO.each check
                    [ ( [], "no certificates" )
                    , ( rest, "cover" )
                    , ( entries ++ [ first ], "duplicate" )
                    , ( entries ++ [ { first | name = "extra" } ], "cover" )
                    ]
                , reject ({ first | certificate = fake } :: rest) |> andThen forged
                ]


variants : Context -> Set String -> Task (Set String)
variants ctx seen =
    let
        files =
            [ S.proof """generic v = claim (equal v v) refl
ordered : comparable -> Proof
ordered v = claim (equal v v) refl
character = claim (equal (case 'x' of
        'x' -> 'x'
        _ -> 'y'
        ) 'x') refl
tag = claim (equal (case 1 of
            0 -> 0
            _ -> 1
        ) 1) refl
unit = claim (equal (case () of
             () -> ()
        ) ()) refl
record = claim (equal (let r = { x = 2 }
                        in case { r | x = 1 } of
                            ({ x } as a) -> a.x
                      ) 1) refl"""
            ]
    in
    S.roundTrip ctx files |> andThen (\rows -> missingFields ctx (S.encode (S.bundle files rows)) seen)


codec : Context -> String -> Set String -> Task (Set String)
codec ctx path seen =
    let
        files =
            [ S.proof "fixture = trivial" ]

        sample =
            D.map2 Tuple.pair (D.field "goal" D.value) (D.field "nodes" (D.list D.value))

        exercise entry ( goal, nodes ) current =
            let
                inject original =
                    IO.decode (D.list D.value) original
                        |> IO.map (\tail -> E.list identity (nodes ++ (tagged "NAssume" [ ( "p", goal ) ] :: tail)))

                validate certificate =
                    let
                        data =
                            Bundle files [ { entry | certificate = certificate } ]
                    in
                    S.replay ctx data
                        |> andThen (\report -> IO.check ("Invalid judgment control " ++ S.details report) (report.ok && List.length report.results == 1 && List.all S.verified report.results))
                        |> andThen (\_ -> missingFields ctx (S.encode data) current)
            in
            J.edit [ Field "nodes" ] inject entry.certificate |> andThen validate

        test rows =
            case (S.bundle files rows).certificates of
                [ entry ] ->
                    IO.run 0 (IO.probe ctx path "Codec" E.null)
                        |> andThen (.stdout >> IO.json (D.list sample))
                        |> andThen
                            (\samples ->
                                if List.isEmpty samples then
                                    Failed "No codec judgments"

                                else
                                    List.foldl (\item -> andThen (exercise entry item)) (Done seen) samples
                            )

                _ ->
                    Failed "Expected a single control certificate"
    in
    IO.compile ctx.tests "Codec.elm" path
        |> andThen (\_ -> S.roundTrip ctx files)
        |> andThen test


{-| Exercise the native layout with a checked, full-width intermediate.
NTrueIntro remains the final, closed proof of the source obligation.
-}
runtime : Context -> String -> Set String -> Task (Set String)
runtime ctx dir seen =
    let
        path =
            dir ++ "/runtime.json"

        nodes =
            [ Field "targets", Index 0, Field "certificates", Index 0, Field "certificate", Field "nodes" ]

        wide =
            tagged "EWide" [ ( "n", E.string "-9223372036854775808" ) ]

        prefix raw =
            IO.decode (D.list D.value) raw
                |> IO.map (\tail -> E.list identity (tagged "NRefl" [ ( "e", wide ) ] :: tail))

        checked data =
            IO.decode (D.keyValuePairs D.value) data
                |> andThen (S.request ctx "replay")
                |> andThen (S.expectRows [ "fixture" ] [])
                |> andThen (\_ -> missingFields ctx data seen)
    in
    S.write dir [ S.proof "fixture = trivial" ]
        |> andThen (\_ -> IO.success (Cli.command ctx dir [ "check", "Proofs.elm", "--target=eco-native", "--certificate=" ++ path ]))
        |> andThen (\_ -> IO.read path)
        |> andThen (IO.json D.value)
        |> andThen (J.edit nodes prefix)
        |> andThen checked


run : Context -> Task ()
run ctx =
    let
        check expected seen =
            let
                count =
                    Set.foldl (\name n -> n + List.length (String.indexes "." name)) 0 seen

                diff a b =
                    Set.diff a b |> Set.toList |> String.join ", "
            in
            if Set.toList expected == Set.toList seen then
                IO.log ("Removed " ++ String.fromInt count ++ " required fields across " ++ String.fromInt (Set.size seen) ++ " certificate layouts.")

            else
                Failed ("Missing " ++ diff expected seen ++ "\nUnexpected " ++ diff seen expected)

        suite dir expected =
            let
                exercise sample =
                    andThen (exports ctx (dir ++ "/proof.json") sample)
            in
            List.foldl exercise
                (Done Set.empty)
                [ ( [ "self-check" ], 82 )
                , ( [ "check", "examples/stack" ], 5 )
                , ( [ "check", "examples/ledger" ], 5 )
                , ( [ "check", "examples/merge" ], 6 )
                ]
                |> andThen (variants ctx)
                |> andThen (codec ctx (dir ++ "/codec.js"))
                |> andThen (runtime ctx dir)
                |> andThen (check expected)
    in
    IO.temporary (ctx.work ++ "/certificates-") (\dir -> layouts ctx |> andThen (suite dir))
