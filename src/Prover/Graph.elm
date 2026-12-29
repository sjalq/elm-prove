module Prover.Graph exposing (components, hasMutualCycle, orderBy)

import Dict exposing (Dict)
import Set exposing (Set)


{-| Visit the transpose in decreasing finish order. Only dependencies inside
the declaration set can form a component.
-}
components : (body -> Set String) -> Dict String { fn | name : String, body : body } -> List (List { fn | name : String, body : body })
components dependencies pending =
    let
        edges name fn acc =
            let
                add dependency graph =
                    -- fallback-ok: The first incoming edge starts the caller list.
                    Dict.insert dependency (name :: Maybe.withDefault [] (Dict.get dependency graph)) graph
            in
            Set.foldl add acc (dependencies fn.body)

        callers =
            Dict.foldl edges Dict.empty pending

        visit stack left group =
            case stack of
                [] ->
                    ( left, group )

                name :: rest ->
                    case Dict.get name left of
                        Nothing ->
                            visit rest left group

                        Just fn ->
                            let
                                more =
                                    -- fallback-ok: A root declaration has no callers.
                                    Dict.get name callers |> Maybe.withDefault []
                            in
                            visit (more ++ rest) (Dict.remove name left) (fn :: group)

        collect fn ( left, groups ) =
            case visit [ fn.name ] left [] of
                ( _, [] ) ->
                    ( left, groups )

                ( remaining, group ) ->
                    ( remaining, group :: groups )
    in
    List.foldr collect ( pending, [] ) (orderBy dependencies pending) |> Tuple.second


type Work a
    = Visit String
    | Finish a


{-| Postorder the call graph with an explicit stack. Remove a declaration
on entry, so a shared dependency is inspected once and a back edge cannot
restart the traversal. A cycle has no first admissible member. Its first
unresolved dependency will block admission when we visit the result.
-}
orderBy : (body -> Set String) -> Dict String { fn | body : body } -> List { fn | body : body }
orderBy dependencies declarations =
    let
        walk remaining stack reversed =
            case stack of
                [] ->
                    List.reverse reversed

                (Finish fn) :: rest ->
                    walk remaining rest (fn :: reversed)

                (Visit name) :: rest ->
                    case Dict.get name remaining of
                        Nothing ->
                            walk remaining rest reversed

                        Just fn ->
                            let
                                pending =
                                    Dict.remove name remaining

                                enqueue dependency tail =
                                    if Dict.member dependency pending then
                                        Visit dependency :: tail

                                    else
                                        tail
                            in
                            walk pending (Set.foldl enqueue (Finish fn :: rest) (dependencies fn.body)) reversed
    in
    walk declarations (List.map Visit (Dict.keys declarations)) []


{-| Follow dependencies through other declarations. Direct recursion is
checked separately for structural descent.
-}
hasMutualCycle : (body -> Set String) -> Dict String { a | body : body } -> { b | body : body, name : String } -> Bool
hasMutualCycle dependencies functions func =
    let
        visit pending visited =
            case pending of
                [] ->
                    False

                name :: rest ->
                    if name == func.name then
                        True

                    else if Set.member name visited then
                        visit rest visited

                    else
                        case Dict.get name functions of
                            Nothing ->
                                visit rest (Set.insert name visited)

                            Just decl ->
                                visit (Set.toList (dependencies decl.body) ++ rest) (Set.insert name visited)
    in
    visit (Set.toList (Set.remove func.name (dependencies func.body))) Set.empty
