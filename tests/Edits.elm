module Edits exposing (replace, within)

{-| elm-syntax columns count code points, while String.slice uses UTF-16.
Apply non-overlapping replacements to the original source in source order.
-}

import Array
import Elm.Syntax.Node as Node exposing (Node)
import Elm.Syntax.Range exposing (Location, Range)


offsets : String -> (Location -> Int)
offsets source =
    let
        add line ( start, rows ) =
            ( start + String.length line + 1, ( start, line ) :: rows )

        lines =
            String.lines source |> List.foldl add ( 0, [] ) |> Tuple.second |> List.reverse |> Array.fromList

        offset pos =
            case Array.get (pos.row - 1) lines of
                Nothing ->
                    -1

                Just ( start, line ) ->
                    start + String.length (String.fromList (List.take (pos.column - 1) (String.toList line)))
    in
    offset


replace : String -> List ( Range, String ) -> Result String String
replace source edits =
    let
        offset =
            offsets source

        change ( range, value ) =
            ( offset range.start, offset range.end, value )

        apply from pieces pending =
            case pending of
                [] ->
                    Ok (String.concat (List.reverse (String.dropLeft from source :: pieces)))

                ( start, end, value ) :: rest ->
                    if start < from || start >= end || String.slice start end source == value then
                        Err "Overlapping, invalid or ineffective source edit"

                    else
                        apply end (value :: String.slice from start source :: pieces) rest
    in
    apply 0 [] (List.sortBy (\( i, _, _ ) -> i) (List.map change edits))


within : String -> Node a -> ( String, String ) -> Result String String
within source node ( before, after ) =
    let
        range =
            Node.range node

        offset =
            offsets source

        start =
            offset range.start

        end =
            offset range.end
    in
    case String.split before (String.slice start end source) of
        [ prefix, suffix ] ->
            if before == after || String.isEmpty before then
                Err "Ineffective mutation"

            else
                Ok (String.left start source ++ prefix ++ after ++ suffix ++ String.dropLeft end source)

        _ ->
            Err ("Expected exactly one occurrence of " ++ before ++ " at line " ++ String.fromInt range.start.row)
