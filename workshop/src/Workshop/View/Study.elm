module Workshop.View.Study exposing (lessonPage, question, skillState)

import Html as H exposing (Html, button, div, span, text)
import Html.Attributes as A exposing (class, id)
import Html.Events exposing (onClick)
import Random
import Set
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lesson)
import Workshop.Progress as Progress
import Workshop.State as State exposing (Dialog(..), Mode(..), Model, Msg(..), Page(..), Round)
import Workshop.View.Common exposing (..)
import Workshop.View.Example as Example
import Workshop.View.Lab as Lab


skillState : Model -> Lesson -> ( String, String )
skillState model item =
    if Set.member item.number model.earned then
        ( "done", "Complete" )

    else if Progress.complete item model.progress then
        ( "pending", "Needs earlier skills" )

    else if not (List.all (\n -> Set.member n model.earned) item.needs) then
        ( "later", "Preview" )

    else if Progress.status item model.progress == Progress.InProgress then
        ( "started", "Started" )

    else
        ( "ready", "Ready" )


question : Int -> Lesson -> Mode -> Bool -> Maybe Bool -> Html Msg
question seed item mode completed answer =
    let
        ( key, title, q ) =
            case mode of
                Guided ->
                    ( "guide", "Check your reasoning", item.guide )

                Independent ->
                    ( "solo", "Use it on a new example", item.solo )

                Mixed ->
                    ( "mixed", "Try a different example", item.review )

        correctFirst =
            Random.step (Random.int 0 1) (Random.initialSeed (seed + item.number * 3 + String.length key)) |> Tuple.first |> (==) 0

        selection =
            if completed then
                Just True

            else
                answer

        step =
            case mode of
                Guided ->
                    span [ class "questionNumber" ] [ text "1" ]

                Independent ->
                    span [ class "questionNumber" ] [ text "2" ]

                Mixed ->
                    empty

        fixed =
            completed || (mode == Mixed && answer /= Nothing)

        option correct =
            let
                choice =
                    if correct then
                        q.right

                    else
                        q.other

                chosen =
                    selection == Just correct
            in
            button [ A.classList [ ( "answer", True ), ( "selected", chosen ), ( "incorrect", chosen && not correct ) ], onClick (Answer mode correct), attr "aria-pressed" (bool chosen), A.disabled fixed ]
                [ span [ class "spot", attr "aria-hidden" "true" ]
                    [ if chosen then
                        icon
                            (if correct then
                                "ok"

                             else
                                "x"
                            )

                      else
                        empty
                    ]
                , span [ class "words" ] (format choice.text)
                ]

        tip right =
            [ H.strong []
                [ text
                    (if right then
                        "Correct. "

                     else if mode == Mixed then
                        "Look again. "

                     else
                        "Try again. "
                    )
                ]
            , span []
                (format
                    (if right then
                        q.right.feedback

                     else
                        q.other.feedback
                    )
                )
            ]
    in
    H.section [ class "challenge", attr "data-q" key ]
        [ H.h2 [] [ step, text title ]
        , H.p [ class "question", id ("q-" ++ key) ] (format q.prompt)
        , div [ class "answers", attr "role" "group", attr "aria-labelledby" ("q-" ++ key) ] [ option correctFirst, option (not correctFirst) ]
        , div [ id ("feedback-" ++ key), attr "role" "status", A.tabindex -1, A.classList [ ( "feedback", selection /= Nothing ), ( "bad", selection == Just False ) ] ] (Maybe.map tip selection |> Maybe.withDefault [])
        ]


practice : Model -> Lesson -> Html Msg
practice model item =
    let
        r =
            Progress.forLesson item model.progress

        done =
            Progress.complete item model.progress
    in
    div [ id "check" ]
        [ div [ id "work" ]
            [ question model.seed item Guided r.guided model.guide
            , question model.seed item Independent r.checked model.solo
            , Lab.challenge item model
            , if done then
                el "tools another"
                    [ H.small []
                        [ text
                            (if Progress.status item model.progress == Progress.Independent then
                                "Solved independently."

                             else
                                "Completed with practice."
                            )
                        ]
                    , action "tinted" (Open (Practice (Round [ item.number ] 0 False Nothing []))) "Try a different example"
                    ]

              else
                empty
            ]
        ]


journey : Model -> Lesson -> Html Msg
journey model item =
    let
        target =
            model.progress.branch

        branch =
            Catalogue.route target

        position =
            1 + List.length (List.filter (\l -> l.number < item.number) branch)

        missing =
            Catalogue.route item.number
                |> List.filter (\l -> l.number /= item.number && not (Set.member l.number model.earned))
                |> List.head

        prerequisite n =
            lesson n (Catalogue.get n).title

        info =
            if target == 0 then
                if item.number == 1 then
                    tree 16 True "First proof path"

                else
                    tree item.number False "What this uses"

            else
                tree target True (Catalogue.get target).title
    in
    el "journey"
        [ el "flex spread"
            [ info
            , H.small []
                [ text
                    (if target == 0 then
                        item.group

                     else
                        "Step " ++ number position ++ " of " ++ number (List.length branch)
                    )
                ]
            ]
        , case missing of
            Just earlier ->
                el "previewLine" [ text "First missing skill · ", prerequisite earlier.number ]

            Nothing ->
                empty
        , if List.isEmpty item.needs || (Just item.needs == Maybe.map (\l -> [ l.number ]) missing) then
            empty

          else
            el "prereq" (text "Builds on " :: List.intersperse (text " · ") (List.map prerequisite item.needs))
        ]


ending : Model -> Lesson -> Html Msg
ending model item =
    let
        target =
            model.progress.branch

        branch =
            Catalogue.route target

        done =
            Progress.complete item model.progress

        finished =
            List.all (\l -> Set.member l.number model.earned) branch

        next =
            if done && not finished then
                Just (Progress.next model.earned target)

            else
                List.filter (\l -> l.number > item.number) branch |> List.head

        previous =
            List.filter (\l -> l.number < item.number) branch |> List.reverse |> List.head

        child l =
            link (Learn l.number "")
                [ class "branchChild" ]
                [ dot model l, span [] [ text l.title, H.small [] [ text (Tuple.second (skillState model l)) ] ], icon "next" ]

        children =
            Catalogue.children item.number

        forward =
            case next of
                Just l ->
                    let
                        ready =
                            List.all (\n -> Set.member n model.earned) l.needs

                        call =
                            if ready then
                                "Next"

                            else
                                "Preview"
                    in
                    link (Learn l.number "")
                        [ class
                            (if ready then
                                "link studyLink primary"

                             else
                                "link studyLink"
                            )
                        ]
                        [ text (call ++ " · " ++ l.title), icon "arrow" ]

                Nothing ->
                    tree 0 False "Choose another goal"

        completion =
            if target == 16 then
                "You proved that saving and popping returns the title and the entire earlier history. The editor still has to keep the history it gets back."

            else if target == 0 then
                "You can trace a checked guarantee from the Elm program to the individual rules that justify it."

            else
                "Try explaining the result in your own words. What could still go wrong without breaking the promise?"
    in
    div [ id "end" ]
        [ if finished && next == Nothing then
            el "notice"
                [ H.h3 []
                    [ text
                        (if target == 0 then
                            "You’ve completed the skill tree"

                         else
                            "Branch complete"
                        )
                    ]
                , para completion
                ]

          else
            empty
        , if List.length children > 1 || (List.length children == 1 && List.head children /= next) then
            el "stepAfter" [ H.h3 [] [ text "Where this skill leads" ], el "nextBranches" (List.map child children) ]

          else
            empty
        , el "ending"
            [ case previous of
                Just l ->
                    link (Learn l.number "") [ class "studyLink link" ] [ icon "prev", text "Previous lesson" ]

                Nothing ->
                    tree target True "Explore the tree"
            , forward
            ]
        ]


sourceLink : String -> String -> Html Msg
sourceLink path label =
    H.a [ class "quietLink", A.href ("../" ++ path), A.target "_blank", A.rel "noopener" ] [ icon "source", text label ]


explanation : Model -> Lesson -> String
explanation model item =
    let
        choice =
            (State.example item.number model).choice
    in
    if item.number == 1 && choice == 0 then
        "The first click restores Draft, so this test passes. It asks nothing about the next click."

    else if item.number == 2 && choice == 0 then
        "The title changed to Draft as expected. Select Whole document to see what happened to Idea."

    else if item.number == 3 && choice > 0 then
        "This time there was an earlier title to lose. Checking both fields catches the bug."

    else if item.number == 16 && choice == 1 then
        "The changed definition returns `Empty` even when the earlier stack still holds Idea. The two sides no longer match."

    else
        item.explanation


type Section
    = Worked
    | Laboratory
    | YourTurn


lessonTabs : Model -> Lesson -> Section -> Html Msg
lessonTabs model item current =
    let
        record =
            Progress.forLesson item model.progress

        checks =
            case item.challenge of
                Nothing ->
                    [ record.guided, record.checked ]

                Just _ ->
                    [ record.guided, record.checked, record.solved ]

        solved =
            checks |> List.filter identity |> List.length |> number

        total =
            number (List.length checks)

        count =
            span [ class "checkCount", A.title "Questions solved" ] [ text (solved ++ "/" ++ total) ]

        tab section part name extra =
            let
                attrs =
                    [ class "lessonTab", aria name, attr "data-part" part ]
                        ++ (if section == YourTurn then
                                [ attr "aria-description" (solved ++ " of " ++ total ++ " questions solved") ]

                            else
                                []
                           )
            in
            link (Learn item.number part)
                (if current == section then
                    attr "aria-current" "page" :: attrs

                 else
                    attrs
                )
                [ text name, extra ]
    in
    H.nav [ class "lessonTabs", aria "Lesson sections" ]
        [ tab Worked "" "Example" empty
        , if List.isEmpty item.labs then
            empty

          else
            tab Laboratory "lab" "Elm lab" empty
        , tab YourTurn "check" "Your turn" count
        ]


references : Int -> Html Msg
references n =
    el "exampleLinks"
        [ link (Learn n "words") [] [ text "What the words mean" ]
        , link (Learn n "evaluation") [] [ text "Evaluation" ]
        ]


workedExample : Model -> Lesson -> String -> Html Msg -> Html Msg
workedExample model item part next =
    let
        n =
            item.number

        example =
            Example.worked item model
    in
    el "lessonLayout"
        [ el "lessonMain"
            [ references n
            , H.p [ class "prompt" ] (format item.situation)
            , H.p [ class "introNeed" ] (format item.need)
            , H.p [ class "introWalk" ] (format item.walk)
            , example.illustration
            , para (explanation model item)
            , H.p [ class "rule" ] (format item.rule)
            , Lab.compare model n part
            , if n == 14 then
                H.details [ class "sourcePlace" ]
                    [ H.summary [] [ text "Where does this go in a real project?" ]
                    , para "Put your functions in `src/` and the proof declarations in `proofs/`. Import the functions and the proof library in the proof file."
                    , sourceLink "examples/stack/proofs/StackProofs.elm" "Read the project’s stack proofs"
                    ]

              else
                empty
            , next
            ]
        , example.words
        ]


lessonPage : Model -> Int -> String -> List (Html Msg)
lessonPage model n part =
    let
        item =
            Catalogue.get n

        section =
            if List.member part [ "check", "exercise" ] then
                YourTurn

            else if part == "lab" && not (List.isEmpty item.labs) then
                Laboratory

            else
                Worked

        next =
            el "sectionNext"
                [ if section == Worked && not (List.isEmpty item.labs) then
                    link (Learn n "lab") [ class "link studyLink" ] [ icon "lab", text "Try it in Elm" ]

                  else
                    empty
                , link (Learn n "check") [ class "link studyLink primary" ] [ text "Your turn", icon "arrow" ]
                ]
    in
    [ journey model item
    , H.h1 [] (format item.heading)
    , lessonTabs model item section
    , case section of
        Worked ->
            workedExample model item part next

        Laboratory ->
            div [] (List.map (Lab.lab model item part) item.labs ++ [ next ])

        YourTurn ->
            div []
                [ el "lessonLayout quiz"
                    [ H.aside [ class "reminder" ]
                        [ H.h3 [] [ text "From the example" ]
                        , para item.situation
                        , references n
                        ]
                    , practice model item
                    ]
                , ending model item
                ]
    , H.footer [ class "learnFooter" ]
        [ el "flex spread"
            [ if n == 1 then
                tree 0 True "See what comes next"

              else
                tree n False "Trace these prerequisites"
            , case item.source of
                Just ( path, label ) ->
                    sourceLink path label

                Nothing ->
                    empty
            ]
        ]
    ]
