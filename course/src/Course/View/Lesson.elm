module Course.View.Lesson exposing (view)

{-| One skill, taught: where it sits, the explanation, the check, and what it
unlocks.
-}

import Course.Content as Content
import Course.Figure as Figure
import Course.Icon as Icon
import Course.Inline as Inline
import Course.Lab as Lab
import Course.Layout as Layout
import Course.Skill exposing (Block(..), Check(..), Exhibit(..), Lab, Option, Question, SkillId)
import Course.Tree as Tree exposing (Status(..))
import Course.Types exposing (Model, Msg(..), Reply)
import Course.View.Code as Code
import Course.View.Figure
import Course.View.Lab
import Course.View.Tree as TreeView
import Dict
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events
import Set


view : Model -> SkillId -> Html Msg
view model id =
    let
        meta =
            Tree.meta id

        content =
            Content.lesson id

        state =
            Tree.status model.mastered id
    in
    Html.div [ Attr.class "lesson-layout" ]
        [ Html.article [ Attr.class ("lesson " ++ TreeView.branchClass meta.branch) ]
            ([ Html.nav [ Attr.class "crumbs" ]
                [ Html.a [ Attr.href "#", Attr.class "crumb-home" ] [ Icon.back, Html.text "Skill tree" ]
                , Html.span [ Attr.class "crumb-branch" ] [ Html.text (Tree.branchName meta.branch) ]
                ]
             , Html.div [ Attr.class "lesson-title" ]
                [ Html.span [ Attr.class "lesson-icon" ] [ Icon.skill id ]
                , Html.h1 [] [ Html.text meta.title ]
                ]
             , Html.p [ Attr.class "promise" ] [ Html.strong [] [ Html.text "After this you can: " ], Html.text (lowerFirst meta.promise) ]
             , standsOn model id
             ]
                ++ List.map (block model) content.blocks
                ++ [ Html.section [ Attr.class "check" ]
                        (Html.h2 [] [ Html.text "Your turn" ] :: check model id content.check)
                   , finish model id state
                   ]
            )
        , Html.aside [ Attr.class ("minimap " ++ TreeView.branchClass meta.branch) ]
            [ Html.div []
                [ Html.p [ Attr.class "minimap-title" ] [ Html.text "You are here" ]
                , Html.a [ Attr.href "#", Attr.class "minimap-frame", Attr.title "Back to the skill tree" ]
                    [ TreeView.view
                        { mastered = model.mastered
                        , hover = Nothing
                        , current = Just id
                        , fresh = []
                        , scale = 276 / Layout.width
                        , compact = True
                        }
                    ]
                ]
            , branchList model id
            ]
        ]


{-| The other skills of this branch, in the order the course takes them, so a
reader can see how far along the branch they are and step to a neighbour.
-}
branchList : Model -> SkillId -> Html Msg
branchList model id =
    let
        branch =
            (Tree.meta id).branch

        members =
            Tree.all
                |> List.filter (\other -> (Tree.meta other).branch == branch)

        done =
            members
                |> List.filter (\other -> Tree.status model.mastered other == Mastered)
                |> List.length
    in
    case members of
        _ :: _ :: _ ->
            Html.nav []
                [ Html.p [ Attr.class "minimap-title" ]
                    [ Html.strong [] [ Html.text (Tree.branchName branch) ]
                    , Html.span [] [ Html.text (String.fromInt done ++ " of " ++ String.fromInt (List.length members) ++ " mastered") ]
                    ]
                , Html.ul [ Attr.class "rail-list" ] (List.map (branchItem model id) members)
                ]

        _ ->
            Html.text ""


branchItem : Model -> SkillId -> SkillId -> Html Msg
branchItem model current id =
    let
        state =
            Tree.status model.mastered id
    in
    Html.li []
        [ Html.a
            [ Attr.href ("#" ++ Tree.slug id)
            , Attr.classList
                [ ( "rail-item", True )
                , ( chipStatus state, True )
                , ( "rail-item-current", id == current )
                ]
            ]
            [ TreeView.mark state, Html.text (Tree.meta id).title ]
        ]


lowerFirst : String -> String
lowerFirst sentence =
    String.toLower (String.left 1 sentence) ++ String.dropLeft 1 sentence


standsOn : Model -> SkillId -> Html Msg
standsOn model id =
    case (Tree.meta id).needs of
        [] ->
            Html.p [ Attr.class "stands-on" ] [ Html.text "Stands on: nothing but Elm. Start here." ]

        needs ->
            Html.p [ Attr.class "stands-on" ]
                (Html.span [ Attr.class "stands-on-label" ] [ Html.text "Stands on:" ]
                    :: List.map (chip model) needs
                    ++ (if List.all (\need -> Tree.status model.mastered need == Mastered) needs then
                            []

                        else
                            [ Html.span [ Attr.class "stands-on-warning" ] [ Html.text "Not all mastered yet. This lesson uses their words without explaining them again." ] ]
                       )
                )


chip : Model -> SkillId -> Html Msg
chip model id =
    let
        meta =
            Tree.meta id
    in
    Html.a
        [ Attr.href ("#" ++ Tree.slug id)
        , Attr.class ("chip " ++ TreeView.branchClass meta.branch ++ " " ++ chipStatus (Tree.status model.mastered id))
        ]
        [ TreeView.mark (Tree.status model.mastered id), Html.text meta.title ]


chipStatus : Status -> String
chipStatus state =
    case state of
        Mastered ->
            "status-mastered"

        Ready ->
            "status-ready"

        Locked _ ->
            "status-locked"


block : Model -> Block -> Html Msg
block model item =
    case item of
        Para words ->
            Html.p [] (Code.prose words)

        Label words ->
            Html.h3 [ Attr.class "label" ] [ Html.text words ]

        Points items ->
            Html.ul [ Attr.class "points" ] (List.map (\words -> Html.li [] (Code.prose words)) items)

        Code code ->
            Code.block (String.trim code)

        Plain text ->
            Html.pre [ Attr.class "plain" ] [ Html.text (String.trim text) ]

        Steps steps ->
            Html.ol [ Attr.class "steps" ]
                (steps
                    |> List.map
                        (\step ->
                            Html.li []
                                [ Code.block (String.trim step.expression)
                                , Html.p [ Attr.class "step-why" ] (Code.prose step.because)
                                ]
                        )
                )

        Named name words ->
            Html.aside [ Attr.class "named" ]
                [ Html.span [ Attr.class "named-term" ] [ Html.text name ]
                , Html.p [] (Code.prose words)
                ]

        Compare head rows ->
            Html.div [ Attr.class "compare-scroll" ]
                [ Html.table [ Attr.class "compare" ]
                    [ Html.thead [] [ Html.tr [] (List.map (\cell -> Html.th [] (Code.prose cell)) head) ]
                    , Html.tbody [] (List.map (\row -> Html.tr [] (List.map tableCell row)) rows)
                    ]
                ]

        Quote file source ->
            Html.figure [ Attr.class "quote" ]
                [ Html.figcaption [] [ Html.text "From ", Code.inline file ]
                , Code.quoted (String.trim source)
                ]

        Transcript command printed ->
            Html.pre [ Attr.class "plain transcript code-folded" ]
                (Html.span [ Attr.class "prompt code-line" ] [ Html.text ("$ " ++ command) ]
                    :: Code.printed (String.trim printed)
                )

        Picture figure ->
            Course.View.Figure.view (Stepped figure.id) (Dict.get figure.id model.frames) figure

        Run lab ->
            labView model lab


{-| A short cell, such as "2. Translate", stays on one line. Broken in two it
makes a narrow column that is harder to read than a wider one.
-}
tableCell : String -> Html Msg
tableCell cell =
    Html.td [ Attr.classList [ ( "cell-keep", String.length (Inline.plain cell) <= 18 ) ] ] (Code.prose cell)


labView : Model -> Lab -> Html Msg
labView model lab =
    Course.View.Lab.view (Dict.get lab.id model.labs |> Maybe.withDefault (Lab.init lab)) lab


check : Model -> SkillId -> Check -> List (Html Msg)
check model id item =
    case item of
        Solve lab ->
            [ labView model lab ]

        Answer questions ->
            List.indexedMap (question model (Tree.slug id)) questions

        Both lab questions ->
            labView model lab :: List.indexedMap (question model (Tree.slug id)) questions


question : Model -> String -> Int -> Question -> Html Msg
question model skill index item =
    let
        answer =
            Dict.get ( skill, index ) model.answers
                |> Maybe.withDefault { picked = Set.empty, marked = False }

        several =
            List.length (List.filter .correct item.options) > 1

        right =
            answer.marked && isRight item answer
    in
    Html.div [ Attr.class "question" ]
        ([ Html.p [ Attr.class "question-ask" ] (Code.prose item.ask)
         , case item.shows of
            Source code ->
                Code.block (String.trim code)

            Printed text ->
                Html.pre [ Attr.class "plain" ] [ Html.text (String.trim text) ]

            Bare ->
                Html.text ""
         , Html.div [ Attr.classList [ ( "options", True ), ( "options-several", several ) ] ]
            (List.indexedMap (option skill index several answer) item.options)
         ]
            ++ (if several then
                    [ Html.div [ Attr.class "lab-actions" ]
                        [ Html.button [ Attr.class "button button-primary", Events.onClick (Marked skill index) ] [ Html.text "Check my answer" ] ]
                    ]

                else
                    []
               )
            ++ (if right then
                    [ Html.p [ Attr.class "lab-verdict lab-passed" ] [ Html.text "✓ That is it." ] ]

                else if answer.marked then
                    [ Html.p [ Attr.class "lab-verdict lab-open" ] [ Html.text "Not yet. Read the notes above and adjust." ] ]

                else
                    []
               )
        )


isRight : Question -> Reply -> Bool
isRight item answer =
    item.options
        |> List.indexedMap (\index choice -> choice.correct == Set.member index answer.picked)
        |> List.all identity


option : String -> Int -> Bool -> Reply -> Int -> Option -> Html Msg
option skill questionIndex several answer index choice =
    let
        picked =
            Set.member index answer.picked

        shown =
            answer.marked && (picked || several)

        good =
            choice.correct == picked
    in
    Html.button
        [ Attr.classList
            [ ( "option", True )
            , ( "option-picked", picked )
            , ( "option-good", shown && good && picked )
            , ( "option-left", shown && good && not picked )
            , ( "option-bad", shown && not good )
            ]
        , Attr.attribute "aria-pressed"
            (if picked then
                "true"

             else
                "false"
            )
        , Events.onClick (Chose skill questionIndex index)
        ]
        [ Html.span [ Attr.class "option-box" ]
            [ Html.text
                (if picked then
                    "●"

                 else
                    "○"
                )
            ]
        , Html.span [ Attr.class "option-text" ]
            (Code.prose choice.text
                ++ (if shown then
                        [ Html.span [ Attr.class "option-why" ]
                            (Html.strong []
                                [ Html.text
                                    (if good && picked then
                                        "Right. "

                                     else if good then
                                        "Right to leave it. "

                                     else if choice.correct then
                                        "This one does apply. "

                                     else
                                        "Not this one. "
                                    )
                                ]
                                :: Code.prose choice.why
                            )
                        ]

                    else
                        []
                   )
            )
        ]


finish : Model -> SkillId -> Status -> Html Msg
finish model id state =
    case state of
        Mastered ->
            Html.section [ Attr.class "finish finish-done" ]
                [ Html.div [ Attr.class "finish-head" ]
                    [ Html.span [ Attr.class "finish-seal" ]
                        [ Course.View.Figure.drawing 72
                            72
                            "A seal with a tick on it."
                            [ Figure.seal 36 36 30 |> Figure.tone Figure.Green
                            , Figure.mark Figure.Check 36 36 |> Figure.large
                            ]
                        ]
                    , Html.h2 [] [ Html.text "Mastered" ]
                    ]
                , case Tree.unlocks id of
                    [] ->
                        Html.p [] [ Html.text "That was the top of the tree." ]

                    unlocked ->
                        Html.p [ Attr.class "stands-on" ]
                            (Html.span [ Attr.class "stands-on-label" ] [ Html.text "This supports:" ] :: List.map (chip model) unlocked)
                , Html.div [ Attr.class "lab-actions" ]
                    ((case Tree.next model.mastered of
                        Just upcoming ->
                            [ Html.a [ Attr.class "button button-primary", Attr.href ("#" ++ Tree.slug upcoming) ]
                                [ Icon.play, Html.text ("Next: " ++ (Tree.meta upcoming).title) ]
                            ]

                        Nothing ->
                            []
                     )
                        ++ [ Html.a [ Attr.class "button", Attr.href "#" ] [ Html.text "Back to the tree" ] ]
                    )
                ]

        _ ->
            Html.section [ Attr.class "finish" ]
                [ Html.p []
                    [ Html.text "The skill is marked as mastered when you pass the check above. Know it already? "
                    , Html.button [ Attr.class "link", Events.onClick (Skipped id) ] [ Html.text "Mark it as mastered" ]
                    , Html.text "."
                    ]
                ]
