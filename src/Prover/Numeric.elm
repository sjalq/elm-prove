module Prover.Numeric exposing
    ( Operation(..)
    , Target(..)
    , Value(..)
    , bound
    , calculate
    , exactRequired
    , fromWord
    , identityOf
    , label
    , name
    , producesNegativeZero
    , totalModulus
    , translatesOrder
    , word
    )

{-| The numeric interpretation is part of the checked program. Exact
preserves the original mathematical integer algebra with a safe concrete
embedding and the stock Elm primitives for division and modulus. JS can
use that algebra only with evidence for every intermediate. Native
arithmetic forms a ring, but its signed order is not translation invariant.
-}

import Prover.Int64 as I exposing (Int64)


type Target
    = Exact
    | JavaScript
    | EcoNative


name : Target -> String
name target =
    case target of
        Exact ->
            "exact"

        JavaScript ->
            "js"

        EcoNative ->
            "eco-native"


identityOf : Target -> String
identityOf target =
    case target of
        Exact ->
            "exact-int-v1"

        JavaScript ->
            "elm-js-number-i32-div-v1"

        EcoNative ->
            "eco-native-i64-v1"


label : Target -> String
label target =
    case target of
        Exact ->
            "exact (mathematical Int)"

        JavaScript ->
            "js (Elm JavaScript Int)"

        EcoNative ->
            "eco-native (signed i64)"


type Operation
    = Add
    | Subtract
    | Multiply
    | Divide
    | Modulus


totalModulus : Target -> Bool
totalModulus target =
    case target of
        Exact ->
            False

        JavaScript ->
            False

        EcoNative ->
            True


exactRequired : Target -> Bool
exactRequired target =
    case target of
        Exact ->
            False

        JavaScript ->
            True

        EcoNative ->
            False


translatesOrder : Target -> Bool -> Bool
translatesOrder target noOverflow =
    case target of
        Exact ->
            True

        JavaScript ->
            noOverflow

        EcoNative ->
            noOverflow


{-| A proved bound on absolute value. Unknown operands never become
bounded merely because their source type is Int. JS division is special,
since its result goes through ToInt32 even on a zero divisor.
-}
bound : Target -> Operation -> Maybe Int -> Maybe Int -> Maybe Int
bound target op left right =
    let
        addSafe a b =
            if a >= 0 && b >= 0 && a <= I.safeMax && b <= I.safeMax - a then
                Just (a + b)

            else
                Nothing

        mulSafe a b =
            if a == 0 || b == 0 then
                Just 0

            else if a > 0 && b > 0 && a <= I.safeMax && b <= I.safeMax then
                Maybe.map3
                    (\limit wa wb ->
                        if I.order wa (I.divide limit wb) /= GT then
                            I.toSafe (I.multiply wa wb)

                        else
                            Nothing
                    )
                    (I.fromSafe I.safeMax)
                    (I.fromSafe a)
                    (I.fromSafe b)
                    |> Maybe.andThen identity

            else
                Nothing

        both f =
            Maybe.map2 f left right |> Maybe.andThen identity
    in
    case op of
        Add ->
            both addSafe

        Subtract ->
            both addSafe

        Multiply ->
            both mulSafe

        Divide ->
            case target of
                JavaScript ->
                    Just 2147483648

                Exact ->
                    Just 2147483648

                EcoNative ->
                    left

        Modulus ->
            Maybe.map2 (\m _ -> m) left right


{-| The signed zero of a JS number survives evaluation. Only native
arithmetic converts through a two's complement word.
-}
type Value
    = Small Int
    | Wide Int64


word : Value -> Maybe Int64
word value =
    case value of
        Small n ->
            I.fromSafe n

        Wide n ->
            Just n


fromWord : Int64 -> Value
fromWord n =
    case I.toSafe n of
        Just small ->
            Small small

        Nothing ->
            Wide n


calculate : Target -> Operation -> Value -> Value -> Maybe Value
calculate target op a b =
    case target of
        Exact ->
            stock op a b

        JavaScript ->
            stock op a b

        EcoNative ->
            Maybe.map2 (native op) (word a) (word b) |> Maybe.map fromWord


native : Operation -> Int64 -> Int64 -> Int64
native op =
    case op of
        Add ->
            I.add

        Subtract ->
            I.subtract

        Multiply ->
            I.multiply

        Divide ->
            I.divide

        Modulus ->
            I.modulus


producesNegativeZero : Operation -> Value -> Value -> Bool
producesNegativeZero op a b =
    case ( op, a, b ) of
        ( Multiply, Small x, Small y ) ->
            (x == 0 && y < 0) || (y == 0 && x < 0)

        ( Multiply, Wide x, Small y ) ->
            (x == I.zero && y < 0) || (y == 0 && I.negative x)

        ( Multiply, Small x, Wide y ) ->
            (x == 0 && I.negative y) || (y == I.zero && x < 0)

        ( Multiply, Wide x, Wide y ) ->
            (x == I.zero && I.negative y) || (y == I.zero && I.negative x)

        -- fallback-ok: Only multiplication (including unary negation) produces -0.0 from integer operands.
        _ ->
            False


{-| Reject rounded or non-finite arithmetic instead of transporting it as
a proof value. The quotient intentionally uses the stock signed narrowing.
-}
stock : Operation -> Value -> Value -> Maybe Value
stock op a b =
    let
        exact x y result =
            if I.safe x && I.safe y && I.safe result then
                Just
                    (Small
                        (if op /= Modulus && result == 0 then
                            0

                         else
                            result
                        )
                    )

            else
                Nothing
    in
    case ( a, b ) of
        ( Small x, Small y ) ->
            case op of
                Add ->
                    exact x y (x + y)

                Subtract ->
                    exact x y (x - y)

                Multiply ->
                    exact x y (x * y)

                Divide ->
                    exact x y (x // y)

                Modulus ->
                    if x == 0 then
                        Nothing

                    else
                        exact x y (modBy x y)

        -- fallback-ok: A native wide operand has no stock embedding.
        _ ->
            Nothing
