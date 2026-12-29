module Prover.Coverage exposing (check)

import Dict exposing (Dict)
import Prover.Elm exposing (CtorDecl, Pattern(..))
import Set


type alias Family =
    String -> Maybe (List CtorDecl)


{-| The head distinguishes a constructor or literal from a default.
Literal tags never denote a finite constructor family.
-}
patternHead : Pattern -> Maybe ( String, List Pattern )
patternHead pattern =
    case pattern of
        PAs inner _ ->
            patternHead inner

        PCtor tag args ->
            Just ( tag, args )

        PBool True ->
            Just ( "True", [] )

        PBool False ->
            Just ( "False", [] )

        PInt n ->
            Just ( "#" ++ String.fromInt n, [] )

        PString s ->
            Just ( "#" ++ s, [] )

        PChar c ->
            Just ( "#" ++ String.fromChar c, [] )

        -- fallback-ok: Wildcards, variables, unit and records match every typed value.
        _ ->
            Nothing


path : List Pattern -> Maybe ( String, List Pattern )
path row =
    List.head row |> Maybe.andThen patternHead |> Maybe.map (Tuple.mapSecond (\args -> args ++ List.drop 1 row))


{-| Prefer a known head of the candidate, then a column with many
distinct alternatives. This drops incompatible rows before a complete
finite family can duplicate all the wildcard rows across its children.
-}
discriminate : List Pattern -> List (List Pattern) -> Int
discriminate vector rows =
    let
        add p ( tags, count ) =
            case patternHead p of
                Just ( tag, _ ) ->
                    ( Set.insert tag tags, count + 1 )

                Nothing ->
                    ( tags, count )

        choose ( i, ( tags, count ) ) ( best, bestTags, bestCount ) =
            let
                size =
                    Set.size tags
            in
            if size > bestTags || (size == bestTags && count > bestCount) then
                ( i, size, count )

            else
                ( best, bestTags, bestCount )
    in
    case vector of
        first :: _ :: _ ->
            if patternHead first /= Nothing then
                0

            else
                case List.indexedMap Tuple.pair vector |> List.filter (Tuple.second >> patternHead >> (/=) Nothing) of
                    ( i, _ ) :: _ ->
                        i

                    [] ->
                        List.foldl (List.map2 add) (List.map (always ( Set.empty, 0 )) vector) rows
                            |> List.indexedMap Tuple.pair
                            |> List.foldl choose ( 0, 0, 0 )
                            |> (\( index, _, _ ) -> index)

        -- fallback-ok: A single column has no alternative pivot.
        _ ->
            0


moveRow : Int -> List Pattern -> List Pattern
moveRow column row =
    if column == 0 then
        row

    else
        case List.drop column row of
            x :: xs ->
                x :: (List.take column row ++ xs)

            [] ->
                row


moveMatrix : Int -> List (List Pattern) -> List (List Pattern)
moveMatrix column matrix =
    if column == 0 then
        matrix

    else
        List.map (moveRow column) matrix


splitMatrix : Maybe String -> Int -> List (List Pattern) -> List (List Pattern)
splitMatrix tag arity rows =
    let
        split row =
            case path row of
                Nothing ->
                    Just (List.repeat arity PWild ++ List.drop 1 row)

                Just ( name, fields ) ->
                    if Just name == tag then
                        Just fields

                    else
                        Nothing
    in
    List.filterMap split rows


{-| Does this vector match a value that no earlier row matches? A final
wildcard asks the same question for exhaustiveness. Specializing a row
retains every other column, including overlapping nested patterns.
-}
useful : Int -> Family -> List (List Pattern) -> List Pattern -> Result String ( Bool, Int )
useful budget family matrix vector =
    let
        left =
            budget - max 1 (List.length matrix)
    in
    if left <= 0 then
        Err "Pattern coverage check exceeds budget"

    else
        let
            column =
                discriminate vector matrix

            rows =
                moveMatrix column matrix

            candidate =
                moveRow column vector
        in
        if List.any (List.all (patternHead >> (==) Nothing)) rows then
            Ok ( False, left )

        else
            case candidate of
                [] ->
                    Ok ( List.isEmpty rows, left )

                p :: tail ->
                    let
                        match tag fields current =
                            useful current family (splitMatrix (Just tag) (List.length fields) rows) (fields ++ tail)

                        anyCtor remaining current =
                            case remaining of
                                [] ->
                                    Ok ( False, current )

                                c :: rest ->
                                    case match c.name (List.repeat c.arity PWild) current of
                                        Ok ( True, nextBudget ) ->
                                            Ok ( True, nextBudget )

                                        Ok ( False, nextBudget ) ->
                                            anyCtor rest nextBudget

                                        Err reason ->
                                            Err reason
                    in
                    case patternHead p of
                        Just ( tag, fields ) ->
                            match tag fields left

                        Nothing ->
                            let
                                heads =
                                    List.filterMap (List.head >> Maybe.andThen patternHead >> Maybe.map Tuple.first) rows

                                ctors =
                                    -- fallback-ok: Literal domains always have a missing head.
                                    List.head heads |> Maybe.andThen family |> Maybe.withDefault []
                            in
                            -- An absent constructor can take any suffix missed by the defaults.
                            if List.isEmpty ctors || Set.size (Set.fromList heads) /= List.length ctors then
                                useful left family (splitMatrix Nothing 0 rows) tail

                            else
                                anyCtor ctors left


{-| Discriminate on successive known heads. A default row can overlap
any head, so keep the complete matrix at that point for usefulness.
-}
type Matrix
    = Matrix (List (List Pattern)) (Maybe (Dict String Matrix))


check : Family -> List Pattern -> Result String ()
check family patterns =
    let
        empty =
            Matrix [] (Just Dict.empty)

        insert row ( Matrix rows index, budget ) =
            case ( index, path row ) of
                ( Just children, Just ( tag, rest ) ) ->
                    let
                        child =
                            -- fallback-ok: A new constructor path starts with no alternatives.
                            Dict.get tag children |> Maybe.withDefault empty
                    in
                    insert rest ( child, budget )
                        |> Result.map (\( more, left ) -> ( Matrix (row :: rows) (Just (Dict.insert tag more children)), left ))

                -- fallback-ok: A wildcard in either matrix requires the general check.
                _ ->
                    useful budget family rows row
                        |> Result.andThen
                            (\( kept, left ) ->
                                if kept then
                                    Ok ( Matrix (row :: rows) Nothing, left )

                                else
                                    Err "Redundant case branch"
                            )
    in
    List.foldl (\p -> Result.andThen (insert [ p ])) (Ok ( empty, 131072 )) patterns
        |> Result.andThen
            (\( Matrix rows _, budget ) ->
                useful budget family rows [ PWild ]
                    |> Result.andThen
                        (\( missing, _ ) ->
                            if missing then
                                Err "Non-exhaustive case expression or destructuring pattern"

                            else
                                Ok ()
                        )
            )
