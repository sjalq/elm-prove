module Expressions exposing (Expr, Sort(..), cancellations, cases, domain, imports, live, maxInt, oracle, subjects, viaLambda, viaLet)

import Generator exposing (generate, index, pick, shuffle)
import Scenario as S exposing (Source)


domain : Source
domain =
    S.source "Domain"
        """
type Season = Été Int | Winter

unpack : Season -> Int
unpack season =
    case season of
        Été n -> n
        Winter -> 0

spin : Int -> Bool
spin n = spin (n + 1)

plus : Int -> Int -> Int
plus a b = a + b

cancel : Int -> Int
cancel x = (x + 2) - 2

bump : Int -> Int
bump x = x + 2

guarded : Int -> Int
guarded n = if True then (n + 2) - 2 else modBy 0 n

discard : Int -> Bool -> Int
discard n _ = (n + 2) - 2

outer : Int -> Bool -> Int
outer n b = if b then discard n b else n

recursive : Int -> Bool -> Int
recursive n b = if True then (n + 2) - 2 else recursive n b
"""


maxInt : Int
maxInt =
    9007199254740991


viaLambda : String -> String
viaLambda n =
    "((\\x -> (x + 2) - 2) " ++ n ++ ")"


viaLet : String -> String
viaLet n =
    "(let x = " ++ n ++ " in (x + 2) - 2)"


cancellations : List ( String, String -> String )
cancellations =
    let
        integer =
            Tuple.pair "p : Int -> Proof\n"
    in
    [ integer viaLambda
    , integer viaLet
    , ( "", \n -> "(Domain.cancel " ++ n ++ ")" )
    , ( "", \n -> "(let f = Domain.cancel in f " ++ n ++ ")" )
    , integer (\n -> "(case " ++ n ++ " of x -> (x + 2) - 2)")
    , integer (\n -> "((identity identity " ++ n ++ " + 2) - 2)")
    , integer (\n -> "(((let f = identity in f " ++ n ++ ") + 2) - 2)")
    ]


type Sort
    = Integer
    | Boolean
    | Character
    | Text


type alias Expr =
    { name : String, sort : Sort, term : String }


int : String -> ( Sort, String )
int =
    Tuple.pair Integer


bool : String -> ( Sort, String )
bool =
    Tuple.pair Boolean


parenthesize : Int -> String
parenthesize n =
    "(" ++ String.fromInt n ++ ")"


edges : List Int
edges =
    [ -1, 1, 2147483647, 2147483648, -2147483648, -2147483649, maxInt, -maxInt ]


short : String -> String
short start =
    start ++ " (((\\x -> x + 1) 9007199254740991) == 0)"


conditional : String -> String
conditional n =
    "(if 1 == " ++ n ++ " then 1 else Domain.bump 9007199254740991)"


branch : String -> String
branch value =
    "(case " ++ value ++ " of\n        True -> 1\n        False -> Domain.bump 9007199254740991\n    )"


live : List ( String, String )
live =
    [ ( short "True &&", "False" )
    , ( short "False ||", "False" )
    , ( conditional "0", "1" )
    , ( branch "False", "1" )
    ]


fixed : List ( Sort, String )
fixed =
    let
        boundary n =
            let
                arg =
                    parenthesize n
            in
            [ int (arg ++ " // 1"), int (arg ++ " // (0)"), int ("modBy (-3) " ++ arg) ]
    in
    List.concatMap boundary (0 :: edges)
        ++ [ bool "False && Domain.spin 0"
           , bool "True || Domain.spin 0"
           , int "String.length \"café😄\""
           , bool "'λ' < '😄'"
           , ( Character, "Tuple.second ( 1, '😄' )" )
           , ( Text, "\"é\" ++ \"漢字\"" )
           , bool "({ z = 1, a = True } == { a = True, z = 1 })"
           , int "Domain.unpack (Domain.Été 42)"
           , int "Tuple.second (Tuple.mapSecond (Domain.plus 7) (True,3))"
           , bool "Dict.fromList [(2,1),(1,4),(2,3)] == Dict.fromList [(1,4),(2,3)]"
           , bool "Set.fromList [1,2,1] == Set.fromList [2,1]"
           , bool "Array.get 1 (Array.push 9 (Array.push 7 Array.empty)) == Just 9"
           , bool "List.map ((+) 2) [1,2,3] == [3,4,5]"
           , int "(\\inc -> inc 6) (Domain.plus 2)"
           , int "(\\x -> (\\y -> x - y) 7) 23"
           ]


small : Int -> Int -> ( String, Int )
small depth seed =
    if depth == 0 then
        index 101 seed |> Tuple.mapFirst (\n -> parenthesize (n - 50))

    else
        let
            ( a, s1 ) =
                small (depth - 1) seed

            ( b, s2 ) =
                small (depth - 1) s1

            ( divisor, s3 ) =
                pick 3 [ -5, 7 ] s2

            x =
                "x" ++ String.fromInt depth

            binary op =
                "(" ++ a ++ op ++ b ++ ")"
        in
        pick (binary " + ")
            [ binary " - "
            , binary " // "
            , "(if " ++ a ++ " <= " ++ b ++ " then " ++ a ++ " else " ++ b ++ ")"
            , "(modBy " ++ parenthesize divisor ++ " " ++ a ++ ")"
            , "((\\" ++ x ++ " -> " ++ x ++ " + " ++ b ++ ") " ++ a ++ ")"
            ]
            s3


draw : Int -> Int -> ( List ( Sort, String ), Int )
draw _ seed =
    let
        ( first, s1 ) =
            index 10 seed

        ( second, s2 ) =
            index 10 s1

        ( third, s3 ) =
            index 10 s2

        ( xs, s4 ) =
            shuffle [ first, second + 10, third + 20 ] s3

        ( ys, s5 ) =
            shuffle xs s4

        ( depth, s6 ) =
            index 3 s5

        ( expr, s7 ) =
            small (depth + 1) s6

        ( num, s8 ) =
            pick 0 edges s7

        ( den, s9 ) =
            pick 0 edges s8

        ( value, s10 ) =
            pick 0 edges s9

        ( i, s11 ) =
            index 3 s10

        show =
            String.fromInt

        list f items =
            "[" ++ String.join "," (List.map f items) ++ "]"

        pair n =
            "(" ++ show n ++ "," ++ show (n + 1) ++ ")"

        compareLists collection f =
            let
                side items =
                    collection ++ ".toList (" ++ collection ++ ".fromList " ++ list f items ++ ")"
            in
            bool (side xs ++ " == " ++ side ys)
    in
    case List.map show xs of
        [ a, b, c ] ->
            let
                ( target, s12 ) =
                    pick a [ b, c ] s11

                ( field, s13 ) =
                    pick a [ b, c ] s12
            in
            ( [ int expr
              , int (parenthesize num ++ " // " ++ parenthesize den)
              , int ("Domain.unpack (Domain.Été " ++ parenthesize value ++ ")")
              , int ("Tuple.first (Tuple.mapFirst (Domain.plus " ++ a ++ ") (" ++ b ++ "," ++ c ++ "))")
              , int ("List.foldl (\\x total -> x + total) 0 " ++ list show xs)
              , compareLists "Dict" pair
              , compareLists "Set" show
              , bool ("Array.get " ++ show i ++ " (Array.push " ++ a ++ " (Array.push " ++ b ++ " Array.empty)) == Just " ++ target)
              , bool ("({ a = " ++ a ++ ", b = " ++ b ++ " } == { b = " ++ b ++ ", a = " ++ field ++ " })")
              ]
            , s13
            )

        _ ->
            ( [], s11 )


cases : Int -> Int -> List Expr
cases seed runs =
    let
        dead =
            [ bool (short "False &&"), bool (short "True ||"), int (conditional "1"), int (branch "True") ]
    in
    fixed
        ++ List.concat (generate seed runs draw)
        ++ dead
        |> List.indexedMap (\i ( sort, term ) -> Expr ("v" ++ String.fromInt i) sort term)


imports : String
imports =
    "import Array\nimport Dict\nimport Domain\nimport Set\n"


encoding : Sort -> ( String, String )
encoding sort =
    case sort of
        Integer ->
            ( "Int", "integer" )

        Boolean ->
            ( "Bool", "E.bool" )

        Text ->
            ( "String", "E.string" )

        Character ->
            ( "Char", "E.string << String.fromChar" )


subjects : List Expr -> Source
subjects expressions =
    let
        declaration e =
            e.name ++ " : " ++ Tuple.first (encoding e.sort) ++ "\n" ++ e.name ++ " = " ++ e.term
    in
    S.source "Subjects" (imports ++ "\n" ++ String.join "\n\n" (List.map declaration expressions))


oracle : List Expr -> Source
oracle expressions =
    let
        encode e =
            "(" ++ Tuple.second (encoding e.sort) ++ ") Subjects." ++ e.name

        instances f =
            [ f (String.fromInt (maxInt - 2)), f (String.fromInt maxInt) ]

        probes =
            List.map Tuple.second cancellations
                ++ [ \n -> "(Domain.guarded " ++ n ++ ")"
                   , \n -> "(Domain.outer " ++ n ++ " True)"
                   , \n -> "(Domain.recursive " ++ n ++ " False)"
                   , \n -> "((\\u -> (" ++ n ++ " + 2) - 2) ())"
                   , \n -> "Domain.cancel (if True then " ++ n ++ " else 0)"
                   , \n -> "Domain.cancel (always " ++ n ++ " (0 // 1))"
                   ]

        program =
            """port module Oracle exposing (main)
import Domain
import Json.Encode as E
import Subjects

port done : E.Value -> Cmd msg

main : Program Int () ()
main =
    Platform.worker
        { init = \\mode -> ( (), done (evaluate mode) )
        , update = \\_ state -> ( state, Cmd.none )
        , subscriptions = \\_ -> Sub.none
        }

integer : Int -> E.Value
integer n =
    if n == 0 && 1 / toFloat n < 0 then
        E.object [ ("negativeZero", E.bool True) ]
    else
        E.int n

evaluate : Int -> E.Value
evaluate mode =
    case mode of
        1 -> E.int (modBy 0 mode)
        2 -> E.bool (True && Domain.spin mode)
        3 -> E.list E.bool
                [ isNaN (0 / 0), isInfinite (1 / 0), 1 / (-0.0) < 0, 1 / 0.0 > 0, 0.5 < 1 ]
        4 -> E.int ((9007199254740991 + 1) - 1)
        5 -> E.list E.int [ CANCELLATIONS ]
        6 -> E.bool (0 < 0.5 && not (1 <= 0.5))
        7 -> E.list E.bool
                [ (0.1 + 2) - 2 /= 0.1
                , (0.1 - 2) + 2 /= 0.1
                , (0.1 + 0.2) + 0.3 /= 0.1 + (0.2 + 0.3)
                , 1 + ((0 + 0.1) - 1) /= 0.1 + 0
                , (1.0000000000000002 + 2 <= 1 + 2) && not (1.0000000000000002 <= 1)
                ]
        _ -> E.list identity
                [ SUBJECTS
                ]
"""
    in
    Source "Oracle.elm"
        (program
            |> String.replace "CANCELLATIONS" (String.join ", " (List.concatMap instances probes))
            |> String.replace "SUBJECTS" (String.join "\n                , " (List.map encode expressions))
        )
