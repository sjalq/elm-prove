module JsonEdit exposing (Key(..), Path, at, drop, edit, findTag, objects, replace, tag, tagged)

{-| Paths refer to the actual public JSON. Preserve unedited subtrees,
including unknown fields, when changing one part of a certificate.
-}

import IO exposing (Task(..), andThen)
import Json.Decode as D
import Json.Encode as E


type Key
    = Field String
    | Index Int


type alias Path =
    List Key


at : Path -> D.Decoder a -> E.Value -> Task a
at path decoder =
    let
        descend key child =
            case key of
                Field name ->
                    D.field name child

                Index n ->
                    D.index n child
    in
    IO.decode (List.foldr descend decoder path)


tag : E.Value -> String
tag value =
    D.decodeValue (D.field "tag" D.string) value |> Result.withDefault "record"


findTag : String -> List E.Value -> Task Int
findTag name nodes =
    case List.filter (\( _, n ) -> tag n == name) (List.indexedMap Tuple.pair nodes) of
        ( i, _ ) :: _ ->
            Done i

        [] ->
            Failed ("Missing certificate node " ++ name)


objects : (Path -> String -> List String -> a -> a) -> E.Value -> a -> a
objects add root start =
    let
        loop rev value acc =
            case D.decodeValue (D.keyValuePairs D.value) value of
                Ok fields ->
                    let
                        keys =
                            List.map Tuple.first fields

                        descend ( name, child ) =
                            loop (Field name :: rev) child
                    in
                    List.foldl descend (add (List.reverse rev) (tag value) keys acc) fields

                Err _ ->
                    case D.decodeValue (D.list D.value) value of
                        Ok values ->
                            List.foldl (\( i, child ) -> loop (Index i :: rev) child) acc (List.indexedMap Tuple.pair values)

                        Err _ ->
                            acc
    in
    loop [] root start


replace : Path -> E.Value -> E.Value -> Task E.Value
replace path replacement =
    edit path (always (Done replacement))


edit : Path -> (E.Value -> Task E.Value) -> E.Value -> Task E.Value
edit path change value =
    case path of
        [] ->
            change value

        (Field name) :: rest ->
            IO.decode (D.keyValuePairs D.value) value
                |> andThen (\fields -> replaceChild name rest fields change)
                |> IO.map E.object

        (Index i) :: rest ->
            IO.decode (D.list D.value) value
                |> andThen (\items -> replaceChild i rest (List.indexedMap Tuple.pair items) change)
                |> IO.map (E.list Tuple.second)


replaceChild : comparable -> Path -> List ( comparable, E.Value ) -> (E.Value -> Task E.Value) -> Task (List ( comparable, E.Value ))
replaceChild key rest fields change =
    case List.filter (Tuple.first >> (==) key) fields of
        [ ( _, old ) ] ->
            edit rest change old
                |> IO.map
                    (\new ->
                        List.map
                            (\( k, v ) ->
                                ( k
                                , if k == key then
                                    new

                                  else
                                    v
                                )
                            )
                            fields
                    )

        _ ->
            Failed "Expected a unique mutation site"


drop : Path -> String -> E.Value -> Task E.Value
drop parent key =
    let
        delete fields =
            if List.any (Tuple.first >> (==) key) fields then
                Done (E.object (List.filter (Tuple.first >> (/=) key) fields))

            else
                Failed ("Missing mutation field " ++ key)
    in
    edit parent (IO.decode (D.keyValuePairs D.value) >> andThen delete)


tagged : String -> List ( String, E.Value ) -> E.Value
tagged name fields =
    E.object (( "tag", E.string name ) :: fields)
