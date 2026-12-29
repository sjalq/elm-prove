module TargetProbes exposing (eco, stock)

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit as J exposing (Key(..))
import Prover.Int64 as I
import Prover.Numeric as Num exposing (Target(..))
import Scenario as S


{-| Run the same expressions through the stock compiler in both modes.
Keep non-finite and large outcomes as text across the port.
-}
stock : Context -> String -> Task ()
stock ctx dir =
    let
        compile options =
            IO.success (IO.process dir "elm" ([ "make", "Probe.elm", "--output=probe.js" ] ++ options))
                |> andThen (\_ -> IO.run 0 (IO.probe ctx (dir ++ "/probe.js") "Probe" E.null))
                |> andThen (\out -> IO.json (D.list D.string) out.stdout)
                |> andThen (\got -> IO.check ("Stock numeric probe: " ++ String.join ", " got) (got == expected))

        expected =
            [ "9007199254740992", "9007199254740992", "9007199254740990", "NaN", "False", "NaN", "-Infinity", "Infinity", "False", "False", "False", "False", "False", "False", "False", "True", "True", "-Infinity", "Infinity", "Infinity", "Infinity", "Infinity", "True", "True" ]
    in
    IO.all
        [ IO.write (dir ++ "/Probe.elm") stockProbe
        , compile []
        , IO.remove (dir ++ "/probe.js")
        , compile [ "--optimize" ]
        , integers JavaScript (javascript ctx dir)
        , laws ctx dir
        ]


stockProbe : String
stockProbe =
    """port module Probe exposing (main)

port done : List String -> Cmd msg

render b =
    if b then "True" else "False"

number x =
    if isNaN x then "NaN"
    else if isInfinite x then (if x < 0 then "-Infinity" else "Infinity")
    else String.fromFloat x

subSelf n = (n * n) - (n * n)

mono x c = not (x <= 0) || x + c <= 0 + c

unordered x y =
    [ x == x, x <= x, x <= y, x < y, y <= x, y < x, x > y, x >= y ]

square : List Int -> Int -> Int
square xs n =
    case xs of
        [] -> n - n
        _ :: rest -> square rest (n * n)

add1 : Int -> Int
add1 x = x + 1

cancel : Int -> Int
cancel x = (x + 2) - 2

probe : Bool -> Int -> List String
probe b n =
    [ String.fromInt (add1 (if b then modBy n 1 else 9007199254740991))
    , String.fromInt (add1 (if b then 0 else 9007199254740991))
    , String.fromInt (cancel (if b then modBy n 1 else 9007199254740991))
    ]

negZero = -1 / (1 / 0)

values =
    probe False 1
    ++ (number (toFloat (square (List.repeat 10 0) 2))
    :: render (square (List.repeat 10 0) 2 == square (List.repeat 10 0) 2)
    :: number (subSelf 1.0e200)
    :: number (-1 / 0)
    :: number (1 / 0)
    :: List.map render (mono (-1 / 0) (1 / 0) :: unordered (0 / 0) 0))
    ++ [ number (1 / negZero)
       , number (1 / (negZero + 0))
       , number (1 / (0 + negZero))
       , number (1 / ((negZero - 0) + 0))
       , number (1 / ((negZero + 0) - 0))
       , render (negZero == 0)
       , render (negZero <= 0 && 0 <= negZero)
       ]

main : Program () () ()
main =
    Platform.worker
        { init = \\_ -> ( (), done values )
        , update = \\_ state -> ( state, Cmd.none )
        , subscriptions = \\_ -> Sub.none
        }
"""


laws : Context -> String -> Task ()
laws ctx dir =
    let
        subjects =
            [ ( "self", "n", "claim (equal ((n * n) - (n * n)) 0) omega" )
            , ( "addZeroRight", "n", "claim (equal (n + 0) n) omega" )
            , ( "addZeroLeft", "n", "claim (equal (0 + n) n) omega" )
            , ( "subAddZero", "n", "claim (equal ((n - 0) + 0) n) omega" )
            , ( "addSubZero", "n", "claim (equal ((n + 0) - 0) n) omega" )
            , ( "same", "x", "claim (equal (x == x) True) refl" )
            , ( "eqBoolTrue", "x y", "assume (equal (x == y) True) (claim (equal x y) auto)" )
            , ( "le", "x", "claim (equal (x <= x) True) omega" )
            , ( "notLe", "x y", "assume (equal (x <= y) False) (claim (equal (y < x) True) omega)" )
            , ( "notLt", "x y", "assume (equal (x < y) False) (claim (equal (y <= x) True) omega)" )
            , ( "greater", "x y", "assume (equal (x > y) False) (claim (equal (x <= y) True) omega)" )
            , ( "greaterEq", "x y", "assume (equal (x >= y) False) (claim (equal (x < y) True) omega)" )
            ]

        source annotated =
            let
                one ( name, args, body ) =
                    (if annotated then
                        name ++ " : " ++ String.repeat (List.length (String.words args)) "Int -> " ++ "Proof\n"

                     else
                        ""
                    )
                        ++ name
                        ++ " "
                        ++ args
                        ++ " = "
                        ++ body
            in
            S.source "Orders" ("import Proof exposing (Proof, claim, equal, assume, auto, omega, refl)\n" ++ String.join "\n" (List.map one subjects))

        consumer =
            S.source "Consumer" """import Orders
nan = 0 / 0
negZero = -1 / (1 / 0)
example = [ Orders.self 1.0e200, Orders.addZeroRight negZero, Orders.addZeroLeft negZero, Orders.subAddZero negZero, Orders.addSubZero negZero, Orders.same nan, Orders.eqBoolTrue negZero 0.0, Orders.le nan, Orders.notLe nan 0, Orders.notLt nan 0, Orders.greater nan 0, Orders.greaterEq nan 0 ]
"""

        rejected =
            S.expectRows [] (List.map (\( name, _, _ ) -> name) subjects)

        -- Recreate the original inferred goals and introductions. Replaying
        -- only the narrower annotated goal would test a source mismatch.
        broaden entry =
            let
                ( bound, variable ) =
                    case entry.name of
                        "Orders.self" ->
                            ( "number", "?0" )

                        "Orders.addZeroRight" ->
                            ( "number", "?0" )

                        "Orders.addZeroLeft" ->
                            ( "number", "?0" )

                        "Orders.subAddZero" ->
                            ( "number", "?0" )

                        "Orders.addSubZero" ->
                            ( "number", "?0" )

                        "Orders.same" ->
                            ( "equatable", "?0" )

                        "Orders.eqBoolTrue" ->
                            ( "equatable", "?2" )

                        "Orders.le" ->
                            ( "comparable", "?0" )

                        _ ->
                            ( "comparable", "?2" )

                sort =
                    E.object [ ( "require", E.string bound ), ( "variable", E.string variable ) ]

                change path tag _ acc =
                    if List.member tag [ "FForAll", "NForAllIntro" ] then
                        acc |> andThen (J.replace (path ++ [ Field "x", Field "sort" ]) sort)

                    else
                        acc
            in
            J.objects change entry.certificate (Done entry.certificate)
                |> IO.map (S.Entry entry.name)

        replay rows =
            let
                bundle =
                    S.bundle [ source False ] rows
            in
            IO.collect broaden bundle.certificates
                |> andThen (\entries -> S.replay ctx { bundle | certificates = entries })
                |> andThen (\r -> rejected r |> andThen (\_ -> IO.check (S.details r) (List.all (.message >> String.contains "Check.accept rejected") r.results)))
    in
    IO.all
        [ S.write dir [ source False, consumer ]
        , IO.compile dir consumer.path "/dev/null"
        , S.check ctx [ source False ] |> andThen rejected
        , S.write dir [ source True ]
        , IO.compile dir "Orders.elm" "/dev/null"
        , S.roundTrip ctx [ source True ] |> andThen replay
        ]


{-| Generate the same arithmetic for each compiler. Every modeled result
must match the actual executable, including signed division and remainders.
The deliberately out-of-range JavaScript computation is observed separately.
-}
integers : Target -> (String -> List String -> Task ()) -> Task ()
integers target run =
    let
        native =
            target == EcoNative

        inputs =
            [ ( 0, 0 ), ( 0, -1 ), ( 0, 1 ), ( 0, 7 ), ( 0, -17 ), ( 1, -1 ), ( 1, 0 ), ( -1, -1 ) ]
                ++ (if native then
                        [ ( 4194304, -1 ), ( -4194304, -1 ), ( 4294967296, -1 ), ( -4294967296, 0 ), ( -4294967296, 1 ) ]

                    else
                        []
                   )

        divisors =
            [ -4194303, -17, -1, 1, 2, 3, 4194303 ]
                ++ (if native then
                        [ 0, 2147483648, -2147483648 ]

                    else
                        []
                   )

        pair ( high, low ) divisor =
            let
                input =
                    Maybe.map3 (\h base l -> I.add (I.multiply h base) l) (I.fromSafe high) (I.fromSafe 2147483648) (I.fromSafe low)

                row x y =
                    let
                        op code left right =
                            case Num.calculate target code (Num.fromWord left) (Num.fromWord right) |> Maybe.andThen Num.word of
                                Just n ->
                                    Done (I.toString n)

                                Nothing ->
                                    Failed ("Unmodeled " ++ Num.name target ++ " operation on " ++ I.toString x ++ " and " ++ I.toString y)
                    in
                    IO.collect identity
                        [ Done (I.toString x)
                        , Done (I.toString y)
                        , op Num.Add x y
                        , op Num.Subtract x y
                        , op Num.Multiply x y
                        , op Num.Divide x y
                        , op Num.Modulus y x
                        , Done
                            (if I.order x y == LT then
                                "lt"

                             else
                                "ge"
                            )
                        ]
                        |> IO.map (String.join " ")
            in
            case ( input, I.fromSafe divisor ) of
                ( Just x, Just y ) ->
                    row x y

                _ ->
                    Failed "Invalid test operand"

        operand ( high, low ) =
            "((" ++ String.fromInt high ++ ") * 2147483648 + (" ++ String.fromInt low ++ "))"

        list render values =
            "[ " ++ String.join ", " (List.map render values) ++ " ]"

        program =
            String.replace "OPERANDS" (list operand inputs) arithmetic
                |> String.replace "DIVISORS" (list String.fromInt divisors)

        observations =
            if native then
                [ "9007199254740991", "0", "0", "2147483648", "equal", "different" ]

            else
                [ "9007199254740990", "18446744073709552000", "0", "-2147483648", "different", "different" ]

        samples =
            List.concatMap (\input -> List.map (pair input) divisors) inputs
    in
    IO.collect identity samples
        |> andThen (\rows -> run program (observations ++ rows))
        |> andThen (\_ -> IO.log (Num.label target ++ " matched both compiler modes on " ++ String.fromInt (List.length samples) ++ " arithmetic pairs, four boundaries and two numeric instantiations."))


arithmetic : String
arithmetic =
    """module Arithmetic exposing (rows)

sample : Int -> Int -> String
sample x y =
    String.join " "
        [ String.fromInt x, String.fromInt y, String.fromInt (x + y)
        , String.fromInt (x - y), String.fromInt (x * y)
        , String.fromInt (x // y), String.fromInt (modBy y x)
        , if x < y then "lt" else "ge"
        ]

boundary : Int -> List String
boundary base =
    let
        n = base * 4194304 - 1
    in
    List.map String.fromInt [ (n + 2) - 2, base * base * 4, base // 0, base // 1 ]

matches x =
    if x + (4294967296 * 4294967296) == x + 0 then "equal" else "different"

rows : List String
rows =
    boundary 2147483648 ++ [ matches 1, matches 1.0 ] ++ List.concatMap (\\x -> List.map (sample x) DIVISORS) OPERANDS
"""


agree : List String -> List String -> Task ()
agree expected got =
    let
        mismatch wanted actual =
            if wanted == actual then
                Nothing

            else
                Just (wanted ++ " vs " ++ actual)
    in
    if got == expected then
        Done ()

    else
        Failed ("Numeric conformance failed. Expected " ++ String.fromInt (List.length expected) ++ " rows, received " ++ String.fromInt (List.length got) ++ ".\n" ++ String.join "\n" (List.filterMap identity (List.map2 mismatch expected got)))


javascript : Context -> String -> String -> List String -> Task ()
javascript ctx dir source expected =
    let
        compile options =
            IO.success (IO.process dir "elm" ([ "make", "Probe.elm", "--output=probe.js" ] ++ options))
                |> andThen (\_ -> IO.run 0 (IO.probe ctx (dir ++ "/probe.js") "Probe" E.null))
                |> andThen (\out -> IO.json (D.list D.string) out.stdout)
                |> andThen (agree expected)
    in
    IO.all
        [ IO.write (dir ++ "/Arithmetic.elm") source
        , IO.write (dir ++ "/Probe.elm") """port module Probe exposing (main)
import Arithmetic
port done : List String -> Cmd msg
main : Program () () ()
main =
    Platform.worker
        { init = \\_ -> ( (), done Arithmetic.rows )
        , update = \\_ state -> ( state, Cmd.none )
        , subscriptions = \\_ -> Sub.none
        }
"""
        , compile []
        , IO.remove (dir ++ "/probe.js")
        , compile [ "--optimize" ]
        ]


eco : Context -> List String -> Task ()
eco ctx args =
    let
        compiler =
            case args of
                [] ->
                    IO.run 0 (IO.process ctx.root "which" [ "eco" ])
                        |> IO.label "Eco is required for native checks. Put eco on PATH or pass the path after --."
                        |> IO.map (.stdout >> String.trim)

                [ path ] ->
                    Done path

                _ ->
                    Failed "Expected at most one Eco compiler path."

        run path dir source expected =
            let
                manifest =
                    String.join "/" (List.reverse (List.drop 2 (List.reverse (String.split "/" path)))) ++ "/share/eco/examples/system/elm.json"

                compile options =
                    IO.success (IO.process dir path ([ "make", "src/Probe.elm", "--output=probe" ] ++ options))
                        |> andThen (\_ -> IO.run 0 (IO.process dir (dir ++ "/probe") []))
                        |> andThen (.stdout >> String.trim >> String.lines >> agree expected)
            in
            IO.all
                [ IO.mkdir (dir ++ "/src")
                , IO.copy manifest (dir ++ "/elm.json")
                , IO.write (dir ++ "/src/Arithmetic.elm") source
                , IO.write (dir ++ "/src/Probe.elm") """module Probe exposing (main)
import Arithmetic
import System
import Stream
main : Platform.Program System.Environment () ()
main =
    System.simpleProgram (\\env -> Stream.logLine (String.join "\\n" Arithmetic.rows) env.stdout)
"""
                , compile []
                , IO.remove (dir ++ "/probe")
                , compile [ "--optimize" ]
                ]
    in
    compiler
        |> andThen IO.real
        |> andThen (\path -> IO.temporary (ctx.work ++ "/eco-") (\dir -> integers EcoNative (run path dir)))
