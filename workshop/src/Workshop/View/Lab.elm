module Workshop.View.Lab exposing (challenge, compare, demoCheck, lab)

import Dict
import Html as H exposing (Html, button, div, span, text)
import Html.Attributes as A exposing (class, id)
import Html.Events as Events exposing (onClick, onInput)
import Workshop.Content exposing (Challenge, Lab, Lesson)
import Workshop.Glossary as Glossary
import Workshop.Labs as Labs
import Workshop.Progress as Progress
import Workshop.Proof as Proof exposing (Job(..), Outcome, Report)
import Workshop.State exposing (Model, Msg(..), Page(..))
import Workshop.View.Common exposing (..)


busy : Model -> Bool
busy model =
    case model.pending of
        Just _ ->
            True

        Nothing ->
            False


running : Model -> Job -> Bool
running model job =
    case model.pending of
        Just pending ->
            Proof.key pending.job == Proof.key job

        Nothing ->
            False


run : Model -> String -> String -> Job -> Html Msg
run model classes label job =
    if running model job then
        button [ class "tinted", onClick Cancel ] [ icon "x", text "Stop checking" ]

    else
        button [ class classes, A.disabled (busy model), onClick (Run job) ] [ icon "play", text label ]


details : ( String, Report ) -> Html Msg
details ( label, report ) =
    let
        one row =
            el "checkedClaim"
                [ H.strong [] [ text row.name ]
                , H.pre [ class "trace-report" ] [ text row.goal ]
                , if row.passed then
                    H.p [ class "small" ] [ text (number row.nodes ++ " saved instructions · " ++ number row.steps ++ " rule applications") ]

                  else
                    para row.message
                ]
    in
    H.details [ class "proofOutput" ]
        (H.summary []
            [ text
                (label
                    ++ " · "
                    ++ (if report.ok then
                            "Checked"

                        else if report.status == "error" then
                            "Error"

                        else
                            "Unproved"
                       )
                )
            ]
            :: (List.map (\err -> H.pre [ class "trace-report" ] [ text err ]) report.errors ++ List.map one report.rows)
        )


comparison : Outcome -> Html Msg
comparison outcome =
    let
        row title a b =
            H.tr []
                [ H.th [ attr "scope" "row" ] [ text title ]
                , H.td [] [ text a ]
                , H.td
                    [ class
                        (if b == "False" then
                            "badText"

                         else
                            ""
                        )
                    ]
                    [ text b ]
                ]
    in
    div [ class "evidenceResult" ]
        [ H.table [ class "proofResults" ]
            [ H.caption [] [ text outcome.title ]
            , H.thead [] [ H.tr [] [ H.th [] [ text "What Undo returns" ], H.th [] [ text "Original" ], H.th [] [ text "After edit" ] ] ]
            , H.tbody [] [ row "Correct title" "Proved" "Proved", row "Title and history" "Proved" "False" ]
            ]
        , para "The changed function returns Draft but discards Idea. The last check proves this specific counterexample, which rules out the second promise."
        , H.details []
            [ H.summary [] [ text "Read the two claims" ]
            , para "The first only checks which title came back. The function `shown` discards the history."
            , block Labs.weak
            , para "The second expects the entire earlier stack back as well."
            , block Labs.code
            , wordList 16 "comparisonWords" (Glossary.forCode 16 (Labs.weak ++ "\n" ++ Labs.code))
            ]
        , H.details [] [ H.summary [] [ text "See the exact failing input" ], block Labs.counter ]
        , H.details [] (H.summary [] [ text "See all five checker results" ] :: List.map details outcome.details)
        ]


output : Model -> Job -> Html Msg
output model job =
    let
        key =
            Proof.key job

        show outcome =
            if key == "undo" && outcome.ok then
                comparison outcome

            else
                div [ A.classList [ ( "result", True ), ( "fail", not outcome.ok ) ] ]
                    ([ H.h3 [] [ text outcome.title ], para outcome.message ] ++ List.map details outcome.details)
    in
    div [ class "output", id ("report-" ++ key), attr "role" "status", A.tabindex -1 ]
        [ if running model job then
            text "Checking locally with elm-prove…"

          else
            Dict.get key model.outcomes |> Maybe.map show |> Maybe.withDefault empty
        ]


demoCheck : Model -> Html Msg
demoCheck model =
    el "demoMore"
        [ run model "plain demoCheck" "Check both versions in elm-prove" CompareUndo
        , output model CompareUndo
        , if Dict.member "undo" model.outcomes then
            el "tools" [ tree 16 True "See the proof path", link (Learn 16 "repair") [] [ text "Fix the broken line" ] ]

          else
            empty
        ]


compare : Model -> Int -> String -> Html Msg
compare model n part =
    case n of
        16 ->
            div []
                [ H.section [ class "runUndo board viz", id "compare" ]
                    [ H.h3 [] [ text "Which claim catches the bug?" ]
                    , para "Here `rest` is the earlier history. Change one line in `pop` and check both promises against each version."
                    , block "Just ( x, rest )   -- Original\nJust ( x, Empty )  -- After the edit"
                    , run model "primary" "Check both versions" CompareUndo
                    , output model CompareUndo
                    ]
                , repair model (part == "repair")
                ]

        17 ->
            H.section [ class "board viz", id "compare" ]
                [ H.h3 [] [ text "Can a different proof step settle the same claim?" ]
                , para "Both attempts use the same Undo code. Only the last line of the proof changes."
                , el "compare" [ div [] [ code "compute 0", text "Leave both calls unopened." ], div [] [ code "refl", text "Calculate and compare." ] ]
                , run model "primary" "Run both attempts" CompareTactics
                , output model CompareTactics
                ]

        _ ->
            empty


field : Model -> String -> String -> String -> (String -> Msg) -> String -> Job -> Html Msg
field model key prompt value set label job =
    H.form [ Events.onSubmit (Run job) ]
        [ H.label [ A.for key ] [ text prompt ]
        , el "flex"
            [ H.input [ A.type_ "text", A.spellcheck False, A.autocomplete False, attr "autocorrect" "off", attr "autocapitalize" "off", id key, A.value value, A.required True, onInput set, A.disabled (running model job) ] []
            , if running model job then
                button [ A.type_ "button", onClick Cancel ] [ text "Stop checking" ]

              else
                button [ A.type_ "submit", class "primary", A.disabled (busy model || String.isEmpty (String.trim value)) ] [ text label ]
            ]
        , output model job
        ]


repair : Model -> Bool -> Html Msg
repair model open =
    let
        source =
            Proof.popDefinition (Proof.patch model.repair)
    in
    H.details ([ class "board viz", id "repair" ] ++ opened open)
        [ H.summary [] [ text "Fix the broken line yourself" ]
        , para "After renaming Idea to Draft to Final, Undo needs to give us Draft and keep Idea for later. In this branch `x` is Draft and `rest` holds Idea."
        , block source
        , field model "repair-value" "What should the last line return?" model.repair RepairLine "Check my fix" (Repair model.repair)
        , wordList 16 "repairWords" (Glossary.forCode 16 source)
        , H.details [] [ H.summary [] [ text "What does the checker have to prove?" ], block Labs.code ]
        ]


challenge : Lesson -> Model -> Html Msg
challenge item model =
    let
        task id_ =
            Labs.get id_ |> Maybe.andThen .challenge |> Maybe.map (drawTask item model id_)
    in
    item.challenge |> Maybe.andThen task |> Maybe.withDefault empty


drawTask : Lesson -> Model -> Int -> Challenge -> Html Msg
drawTask item model key task =
    let
        answer =
            model.entry

        job =
            Solve key answer

        record =
            Progress.forLesson item model.progress

        hole =
            span [ class "hole" ]
                (ink
                    (if String.isEmpty answer then
                        "_____"

                     else
                        answer
                    )
                )

        lines =
            String.split "§" task.code |> List.map ink |> List.intersperse [ hole ] |> List.concat

        label =
            if key == 29 then
                "What measures the work left?"

            else
                "Fill in the underlined step"

        hint =
            case model.clue of
                0 ->
                    [ action "plain" Clue "Give me a clue" ]

                1 ->
                    [ para task.help, action "plain" Clue "See a worked answer" ]

                _ ->
                    [ para task.help, H.p [] [ text "One way to finish is ", code task.solution, text "." ] ]
    in
    H.section [ class "task", id "exercise" ]
        [ H.h2 [] [ span [ class "questionNumber" ] [ text "3" ], text task.label ]
        , para task.instructions
        , H.pre [ class "elm", id "task-code", A.tabindex 0 ] lines
        , field model "task-value" label answer Enter "Check my answer" job
        , if record.solved && answer == record.entry && not (Dict.member (Proof.key job) model.outcomes || running model job) then
            H.p [ class "feedback" ] [ text "Previously checked and saved in your progress." ]

          else
            empty
        , div [ id "clue", attr "aria-live" "polite" ] hint
        , wordList item.number "taskWords" (Glossary.forCode item.number (String.replace "§" answer task.code))
        ]


lab : Model -> Lesson -> String -> Int -> Html Msg
lab model item part key =
    let
        first =
            List.head item.labs == Just key

        body ( spec, draft ) =
            H.details
                ([ class "explore"
                 , id
                    (if first then
                        "lab"

                     else
                        "lab-" ++ number key
                    )
                 , attr "data-lab" (number key)
                 ]
                    ++ opened (first && part == "lab")
                )
                [ H.summary [] [ icon "lab", text ("Try it in Elm · " ++ spec.name) ]
                , editor model item.number spec draft
                ]
    in
    Proof.getLab key model.buffers |> Maybe.map body |> Maybe.withDefault empty


editor : Model -> Int -> Lab -> Proof.Buffer -> Html Msg
editor model here spec draft =
    let
        key =
            spec.id

        names =
            case key of
                32 ->
                    [ "exact", "js", "eco-native" ]

                42 ->
                    [ "Original proof", "Different claim", "Leave steps open" ]

                _ ->
                    case spec.variant of
                        Just alt ->
                            [ if key == 24 then
                                "Guarded caller"

                              else if key == 5 then
                                "Empty rest"

                              else
                                "Original"
                            , alt.label
                            ]

                        Nothing ->
                            []

        files =
            Proof.files spec draft

        caller =
            if key == 24 then
                files |> List.head |> Maybe.map (Tuple.second >> String.split "safeStart op =" >> List.reverse >> List.head >> Maybe.withDefault "" >> (++) "safeStart op =" >> String.trim >> block) |> Maybe.withDefault empty

            else
                empty

        domId =
            "body" ++ number key

        job =
            CheckLab key False

        disabled =
            running model job

        readonly =
            List.concatMap (\( name, source ) -> [ H.p [ class "small" ] [ text name ], block (String.trim source) ]) files

        choose i name =
            button [ class "toggle", A.disabled disabled, attr "aria-pressed" (bool (draft.preset == i)), attr "data-preset" (number i), onClick (Preset key i) ] [ text name ]
    in
    div []
        [ H.p [ class "explanation" ] (format spec.instructions)
        , if List.isEmpty names then
            empty

          else
            el "flex labtools" (List.indexedMap choose names)
        , caller
        , el "flex spread edit-label"
            [ H.label [ A.for domId ] [ text "Lesson.elm", H.small [] [ text " · editable" ] ]
            , button [ class "plain", A.disabled disabled, onClick (Preset key draft.preset) ] [ icon "reset", text "Reset edits" ]
            ]
        , el "editor"
            [ H.pre [ attr "aria-hidden" "true" ] (ink (draft.code ++ "\n"))
            , H.textarea [ id domId, A.spellcheck False, attr "wrap" "off", attr "autocapitalize" "off", attr "autocorrect" "off", A.autocomplete False, A.rows (clamp 4 22 (List.length (String.lines draft.code))), A.value draft.code, onInput (EditLab key), A.readonly disabled ] []
            ]
        , el "tools labbuttons"
            [ run model "primary" "Check proof" job
            , if key == 42 && not disabled then
                run model "tinted" "Replay original" (CheckLab key True)

              else
                empty
            , H.small [] [ text "Runs on this device" ]
            ]
        , output model job
        , wordList here ("labWords" ++ number key) (Glossary.forCode here draft.code)
        , H.details [ class "files" ] ([ H.summary [] [ text "Module header and definitions" ], block (String.trim spec.header) ] ++ readonly)
        ]
