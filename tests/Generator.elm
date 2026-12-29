module Generator exposing (generate, index, pick, shuffle)

{-| Preserve the seeded sequence used by the differential suites.
The largest product here fits exactly within the safe integer range.
-}

import Array


index : Int -> Int -> ( Int, Int )
index length state =
    let
        next =
            modBy 4294967296 (1664525 * state + 1013904223)
    in
    ( floor (toFloat next * toFloat length / 4294967296), next )


pick : a -> List a -> Int -> ( a, Int )
pick first rest state =
    let
        ( i, next ) =
            index (1 + List.length rest) state
    in
    ( List.drop i (first :: rest) |> List.head |> Maybe.withDefault first, next )


shuffle : List a -> Int -> ( List a, Int )
shuffle values initial =
    let
        loop i items state =
            if i <= 0 then
                ( Array.toList items, state )

            else
                let
                    ( j, next ) =
                        index (i + 1) state
                in
                case ( Array.get i items, Array.get j items ) of
                    ( Just a, Just b ) ->
                        loop (i - 1) (items |> Array.set i b |> Array.set j a) next

                    _ ->
                        ( [], next )
    in
    loop (List.length values - 1) (Array.fromList values) initial


generate : Int -> Int -> (Int -> Int -> ( a, Int )) -> List a
generate seed count draw =
    let
        loop i state rev =
            if i == count then
                List.reverse rev

            else
                let
                    ( item, next ) =
                        draw i state
                in
                loop (i + 1) next (item :: rev)
    in
    loop 0 seed []
