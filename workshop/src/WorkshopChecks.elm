port module WorkshopChecks exposing (main)

{-| Compile this small worker for the offline build audit and browser tests.
It reads the same typed lessons as the UI. It isn't shipped in the page.
-}

import Course.Inline as Inline
import Dict
import Json.Encode as E
import Set
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lab, Lesson)
import Workshop.Glossary as Glossary
import Workshop.Labs as Labs
import Workshop.Progress as Progress
import Workshop.State as State
import Workshop.Steps as Steps
import Workshop.Undo as Undo


port results : E.Value -> Cmd msg


main : Program () () Never
main =
    Platform.worker
        { init = \() -> ( (), results audit )
        , update = \msg _ -> never msg
        , subscriptions = \_ -> Sub.none
        }


expect : Bool -> String -> List String
expect ok message =
    if ok then
        []

    else
        [ message ]


traceProblems : Lesson -> List String
traceProblems item =
    let
        n =
            item.number

        choices =
            Steps.choices n

        preview i =
            let
                trace =
                    Steps.explain n i 2 0

                source =
                    String.join "\n" (item.code :: List.map Steps.plain trace.rows)

                words =
                    Glossary.forLesson item source

                readable row =
                    not (String.isEmpty row.reason || String.isEmpty row.label || String.isEmpty row.expression)
                        && Inline.balanced row.reason
                        && modBy 2 (List.length (String.indexes "~" row.expression))
                        == 0
                        && String.contains "~" row.expression
            in
            expect (List.length trace.rows >= 2 && List.all readable trace.rows) "Evaluation needs a marked expression and explanation on each line"
                ++ expect (not (List.isEmpty words)) "No vocabulary"
    in
    List.range 0 (max 0 (List.length choices - 1)) |> List.concatMap preview


problems : Lesson -> List String
problems item =
    let
        n =
            item.number

        prose q =
            [ q.prompt, q.right.text, q.other.text, q.right.feedback, q.other.feedback ]

        prompts =
            [ item.guide, item.solo, item.review ]

        writing =
            [ item.heading, item.situation, item.need, item.walk, item.explanation, item.rule ] ++ List.concatMap prose prompts

        available =
            Catalogue.traceBack n

        ordered =
            n == 1 || (not (List.isEmpty item.needs) && List.all (\earlier -> earlier < n && Dict.member earlier Catalogue.index) item.needs)

        challenge =
            case item.challenge of
                Nothing ->
                    True

                Just lab ->
                    Labs.get lab |> Maybe.andThen .challenge |> Maybe.map (\task -> List.length (String.indexes "§" task.code) == 1 && List.member lab item.labs) |> Maybe.withDefault False
    in
    [ expect (ordered && Set.member 1 available) "Broken prerequisite"
    , expect (State.page ("#" ++ item.slug) == State.Learn n "") "Invalid deep link"
    , expect (List.all Inline.balanced writing) "Unbalanced emphasis or inline code"
    , expect (List.all (\q -> q.right.text /= q.other.text) prompts) "Identical answer choices"
    , expect (List.all (\lab -> Dict.member lab Labs.all) item.labs && challenge) "Missing exercise"
    , traceProblems item
    ]
        |> List.concat
        |> List.map (\why -> "Lesson " ++ String.fromInt n ++ ". " ++ why)


lesson : Lesson -> E.Value
lesson l =
    let
        shape =
            if List.member l.number [ 8, 21, 24, 25, 37, 48, 67, 68, 69 ] then
                "expression"

            else
                "declaration"
    in
    E.object
        [ ( "n", E.int l.number )
        , ( "slug", E.string l.slug )
        , ( "needs", E.list E.int l.needs )
        , ( "guide", E.string (Inline.plain l.guide.right.text) )
        , ( "solo", E.string (Inline.plain l.solo.right.text) )
        , ( "reviewPrompt", E.string (Inline.plain l.review.prompt) )
        , ( "review", E.string (Inline.plain l.review.right.text) )
        , ( "challenge", l.challenge |> Maybe.andThen Labs.get |> Maybe.andThen .challenge |> Maybe.map (.solution >> E.string) |> Maybe.withDefault E.null )
        , ( "labs", E.list E.int l.labs )
        , ( "source", l.source |> Maybe.map (Tuple.first >> E.string) |> Maybe.withDefault E.null )
        , ( "shape", E.string shape )
        , ( "code", E.string l.code )
        ]


labSources : Lab -> List String
labSources spec =
    let
        extra =
            case spec.challenge of
                Just task ->
                    [ task.header ++ String.replace "§" task.solution task.code ]

                _ ->
                    []

        variant =
            case spec.variant of
                Just v ->
                    [ spec.header ++ v.code ]

                _ ->
                    []
    in
    (spec.header ++ spec.code) :: extra ++ variant


audit : E.Value
audit =
    let
        ids =
            List.map .number Catalogue.all

        placed =
            List.concat Catalogue.rows |> List.filter ((/=) 0) |> List.sort

        complete l p =
            Progress.edit l (\r -> { r | guided = True, checked = True, solved = True }) p

        base =
            Progress.begin False

        done =
            List.foldr complete base Catalogue.all

        expected =
            Set.fromList ids

        checks =
            [ expect (ids == List.range 1 (List.length ids) && ids == placed) "The graph must contain each skill exactly once"
            , expect (Set.fromList (List.concatMap .labs Catalogue.all) == Set.fromList (Dict.keys Labs.all)) "Unreachable lab"
            , expect (List.all (\e -> Set.member e.lesson expected) Glossary.all) "Unknown glossary link"
            , expect (Progress.earned done == expected && Set.isEmpty (Progress.earned (complete (Catalogue.get 16) base))) "Prerequisite tracking"
            , expect (Progress.parse False (E.encode 0 (Progress.encode done)) == Ok done) "Saved progress must round-trip"
            , expect (List.all (\e -> not (List.member e.term [ "refl", "equal" ])) (Glossary.forCode 1 "-- refl\nname = \"equal\"")) "Quoted words leaked into definitions"
            , expect ((Undo.run 1 0).passes && not (Undo.run 1 1).passes && not (Undo.run 2 1).passes && (Undo.run 3 0).passes) "Unexpected Undo result"
            , List.concatMap problems Catalogue.all
            ]

        examples =
            List.concatMap
                (\n ->
                    List.map (\i -> Undo.code (Undo.run n i))
                        (List.range 0
                            (if n == 3 then
                                2

                             else
                                1
                            )
                        )
                )
                [ 1, 2, 3 ]
    in
    E.object
        [ ( "problems", E.list E.string (List.concat checks) )
        , ( "lessons", E.list lesson Catalogue.all )
        , ( "labs", E.list E.string (List.concatMap labSources (Dict.values Labs.all)) )
        , ( "undo", E.list E.string (Undo.definition :: examples) )
        , ( "terms", E.int (List.length Glossary.all) )
        ]
