module Workshop.View.Example exposing (worked)

import Html exposing (Html, button, div, span, text)
import Html.Attributes as A exposing (class)
import Html.Events exposing (onClick)
import Workshop.Content exposing (Lesson)
import Workshop.Glossary as Glossary
import Workshop.Labs as Labs
import Workshop.Proof as Proof
import Workshop.State as State exposing (Example, Model, Msg(..))
import Workshop.Steps as Steps exposing (Step, Trace)
import Workshop.Undo as Undo
import Workshop.View.Common exposing (..)


worked : Lesson -> Model -> { illustration : Html Msg, words : Html Msg }
worked item model =
    let
        n =
            item.number

        example =
            State.example n model

        choice =
            example.choice

        trace =
            Steps.explain n choice example.status example.event

        trial =
            Undo.run n choice

        source =
            if n <= 3 then
                Undo.code trial

            else if n == 40 && choice == 1 then
                String.replace "1 + badSize saved" "1 + badSize rest" item.code

            else if n == 4 && choice < 2 then
                String.split "history =" item.code
                    |> List.head
                    |> Maybe.withDefault ""
                    |> (\prefix ->
                            prefix
                                ++ "history =\n    "
                                ++ (if choice == 0 then
                                        "Empty"

                                    else
                                        "Empty |> push \"Idea\""
                                   )
                       )

            else
                item.code

        words =
            List.map Steps.plain trace.rows
                |> (::) source
                |> String.join "\n"
                |> Glossary.forLesson item

        labels =
            Steps.choices n

        choose =
            if List.isEmpty labels then
                empty

            else
                el "exampleBar flex spread"
                    [ Html.strong [] [ text (choiceLabel n) ]
                    , switch labels choice SetChoice
                    ]
    in
    { illustration =
        Html.section [ class "editorTest workedProof", aria "Worked example" ]
            [ choose
            , block source
            , definitions n choice
            , if n == 8 then
                symbols example.symbol

              else
                empty
            , if List.member n [ 30, 31, 35, 38, 39 ] then
                el "tools statusChoices"
                    [ select "Start in" [ "Queued", "Running", "Finished", "Cancelled" ] example.status SetStatus
                    , select "Message" [ "Start", "Complete", "Cancel", "ClearHistory" ] example.event SetEvent
                    ]

              else
                empty
            , picture n example
            , evaluate n example trace
            , if n <= 3 then
                report trial

              else
                empty
            ]
    , words = wordList n "words" words
    }


definitions : Int -> Int -> Html Msg
definitions n choice =
    if n <= 3 then
        Html.details [ class "seeSource" ]
            [ Html.summary [] [ text "What does this version of undo do?" ]
            , block Undo.definition
            , para "The last line restores the first saved title but sets `history` to `[]`. The next call will take the empty-list branch."
            ]

    else if n == 16 then
        Html.details [ class "seeSource" ]
            [ Html.summary [] [ text "See the definition of pop" ]
            , block
                (Proof.popDefinition
                    (if choice == 1 then
                        Labs.broken

                     else
                        Labs.program "Stack"
                    )
                )
            , para "Here `s` is the stack passed to `pop`. The pattern calls the earlier history `rest`. That’s what we need back for the next click."
            ]

    else
        empty


choiceLabel : Int -> String
choiceLabel n =
    case n of
        1 ->
            "Test"

        2 ->
            "Compare"

        3 ->
            "Saved before Undo"

        4 ->
            "Saved titles"

        5 ->
            "Starting stack"

        6 ->
            "Saved before Undo"

        7 ->
            "Preview"

        8 ->
            "Choose b"

        9 ->
            "Earlier history"

        12 ->
            "History"

        15 ->
            "Choose x"

        16 ->
            "Definition of pop"

        22 ->
            "Start with"

        26 ->
            "Build a history"

        28 ->
            "After loading"

        32 ->
            "Upload status"

        33 ->
            "Upload status"

        40 ->
            "Recursive call"

        43 ->
            "Counter"

        45 ->
            "Count"

        46 ->
            "Integer rules"

        _ ->
            "Argument"


evaluate : Int -> Example -> Trace -> Html Msg
evaluate n example trace =
    let
        count =
            List.length trace.rows

        i =
            clamp 0 (count - 1) example.step

        reason =
            trace.rows |> List.drop i |> List.head |> Maybe.map .reason |> Maybe.withDefault ""

        last =
            i + 1 == count
    in
    Html.section [ A.id "evaluation", aria trace.title ]
        [ el "evalHeader flex spread"
            [ Html.h3 [] [ text trace.title ]
            , el "flex evalControls"
                [ Html.small [] [ text (number (i + 1) ++ " of " ++ number count) ]
                , button [ aria "Previous step", A.title "Previous step", A.disabled (i == 0), onClick (PickStep (i - 1)) ] [ icon "prev" ]
                , button
                    [ class "nextStep"
                    , onClick
                        (PickStep
                            (if last then
                                0

                             else
                                i + 1
                            )
                        )
                    ]
                    (if last then
                        [ icon "reset", text "Start over" ]

                     else
                        [ text "Next step", icon "next" ]
                    )
                ]
            ]
        , if List.member n [ 12, 16, 17 ] then
            el "evalGoal"
                [ Html.strong [] [ text "We want back" ]
                , code
                    (if n == 12 && example.choice == 1 then
                        "Just ( \"Draft\", Push \"Idea\" Empty )"

                     else
                        "Just ( x, s )"
                    )
                ]

          else
            empty
        , div [ class "calculation", attr "role" "group", aria "Choose a line to see why it follows" ]
            (List.indexedMap (calculation i) trace.rows)
        , div [ class "evalReason", attr "aria-live" "polite", attr "aria-atomic" "true" ] (format reason)
        ]


calculation : Int -> Int -> Step -> Html Msg
calculation selected index step =
    let
        active =
            selected == index

        display i part =
            if active && modBy 2 i == 1 then
                [ Html.mark [] (ink part) ]

            else
                ink part
    in
    button [ class "calc", attr "aria-pressed" (bool active), onClick (PickStep index) ]
        [ span [ class "lineNo", attr "aria-hidden" "true" ] [ text (number (index + 1)) ]
        , Html.code [] (String.split "~" step.expression |> List.indexedMap display |> List.concat)
        , span [ class "stepLabel" ] [ text step.label ]
        ]


report : Undo.Trial -> Html Msg
report trial =
    let
        row label doc =
            el "testRow" [ span [] [ text label ], code (Undo.value trial.titleOnly doc) ]

        explanation =
            if trial.twice then
                "The second Undo left Draft on screen."

            else if trial.titleOnly then
                "The first title is right. This test didn’t look at the history."

            else if trial.passes then
                "Draft was the only saved title. Nothing else needed saving."

            else
                "We lost " ++ String.join " and " trial.wanted.history ++ " on the first click."
    in
    div [ class "testReport", attr "aria-live" "polite" ]
        [ row "Expected" trial.wanted
        , row "Actual" trial.after
        , el
            ("testResult "
                ++ (if trial.passes then
                        "goodText"

                    else
                        "badText"
                   )
            )
            [ icon
                (if trial.passes then
                    "ok"

                 else
                    "x"
                )
            , Html.strong []
                [ text
                    (if trial.passes then
                        "Pass"

                     else
                        "Fail"
                    )
                ]
            , span [] [ text explanation ]
            ]
        ]


symbols : Int -> Html Msg
symbols selected =
    let
        parts =
            [ ( "∀", "Read this as “for every”. We have to cover both possible settings." )
            , ( "b", "Give the starting setting a name. Both later uses of b refer to this same choice." )
            , ( ": Bool", "The colon tells us which choices are allowed. Bool gives us True and False." )
            , ( ".", "The introduction ends here. Now read what has to be true for each choice." )
            , ( "flipTwice b", "Flip the chosen setting twice." )
            , ( "=", "On paper this means “has the same value as”. Elm uses == to run a comparison." )
            , ( "b", "Compare the result with the setting we started with." )
            ]

        why =
            parts |> List.drop selected |> List.head |> Maybe.map Tuple.second |> Maybe.withDefault ""
    in
    el "symbolReader"
        [ para "Read **∀** as “for every”. Select any part of the statement to see its job."
        , el "formula" (List.indexedMap (\i ( key, _ ) -> toggle (selected == i) (SetSymbol i) key) parts)
        , Html.p [ class "flash", attr "aria-live" "polite" ] [ text why ]
        ]


pile : String -> List String -> Html msg
pile label names =
    let
        tile name =
            span
                [ class
                    (case name of
                        "Draft" ->
                            "plate b"

                        "Idea" ->
                            "plate c"

                        _ ->
                            "plate"
                    )
                ]
                [ text name ]
    in
    el "stack"
        ((if List.isEmpty names then
            [ span [ class "noTitle" ] [ text "Empty" ] ]

          else
            List.map tile names
         )
            ++ [ Html.small [] [ text label ] ]
        )


picture : Int -> Example -> Html Msg
picture n ex =
    let
        choice =
            ex.choice

        stacks items =
            el "lineage draftsLine sketch" (List.intersperse (icon "arrow") items)

        history =
            case choice of
                1 ->
                    []

                2 ->
                    [ "Idea" ]

                3 ->
                    [ "Idea", "Notes" ]

                _ ->
                    [ "?" ]

        edits =
            [ "Draft", "Idea", "Notes" ]

        call =
            List.drop ex.step [ "weave [ 1, 2 ] [ 3, 4, 5 ]", "weave [ 3, 4, 5 ] [ 2 ]", "weave [ 2 ] [ 4, 5 ]", "weave [ 4, 5 ] []", "weave [] [ 5 ]" ] |> List.head |> Maybe.withDefault ""
    in
    case n of
        4 ->
            stacks
                (List.take (choice + 1) [ pile "Before" [], pile "First save" [ "Idea" ], pile "Second save" [ "Draft", "Idea" ] ])

        5 ->
            let
                saved =
                    List.take (2 - choice) edits
            in
            stacks [ pile "Saved" saved, pile "After one" (List.drop 1 saved), pile "After two" [] ]

        6 ->
            stacks [ pile "Saved" (List.take (choice + 1) edits), pile "Expected" (List.drop 1 (List.take (choice + 1) edits)), pile "Got" [] ]

        9 ->
            stacks [ pile "Before" history, pile "Save" ("Draft" :: history), pile "After pop" history ]

        23 ->
            el "lineage draftsLine sketch" [ pile "Recent" [ "Draft", "Idea" ], text "+", pile "Older" [ "Notes" ], icon "arrow", pile "Joined" edits ]

        26 ->
            stacks [ pile "Base" [], pile "History" (List.take choice edits), pile "One more" ("New" :: List.take choice edits) ]

        42 ->
            el "sketch weaveCall" [ code call ]

        50 ->
            el "paperRule sketch" [ div [] [ span [] [ text "left = 2" ], span [] [ text "2 = right" ] ], span [] [ text "left = right" ] ]

        _ ->
            empty
