module Workshop.View exposing (view)

import Html as H exposing (Html, button, div, span, text)
import Html.Attributes as A exposing (class, id)
import Html.Events exposing (onClick, onInput)
import Html.Keyed as Keyed
import Set
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lesson)
import Workshop.Glossary as Glossary
import Workshop.Icon as Icon
import Workshop.Labs as Labs
import Workshop.State as State exposing (Dialog(..), Mode(..), Model, Msg(..), Page(..), Round)
import Workshop.View.Common exposing (..)
import Workshop.View.Study as Study
import Workshop.View.Tree as Tree


view : Model -> Html Msg
view model =
    let
        ( map, label, body ) =
            case model.route of
                Tree target up ->
                    ( True, State.treeUrl target up, Tree.page model target up )

                Learn n part ->
                    ( False, number n, Study.lessonPage model n part )

        main =
            Keyed.node "article"
                [ id "lesson", A.tabindex -1 ]
                [ ( label, div [ class "chapter" ] body ) ]
    in
    div [ A.classList [ ( "workshop", True ), ( "onTree", map ), ( "menuOn", model.menu ), ( "modal", model.dialog /= Closed ) ] ]
        [ button [ class "skip", onClick (Jump "lesson") ] [ text "Skip to lesson" ]
        , if map then
            empty

          else
            sidebar model
        , button [ id "cover", aria "Hide menu", A.tabindex -1, onClick (Menu False) ] []
        , H.main_
            (id "main"
                :: (if model.menu then
                        [ attr "inert" "" ]

                    else
                        []
                   )
            )
            [ top model map
            , if model.storage then
                empty

              else
                el "notice" [ text "Local saving is unavailable. ", action "plain" Export "Download progress" ]
            , main
            ]
        , dialog model
        ]


mixButton : Html Msg
mixButton =
    button [ class "plain", aria "Mixed practice", onClick (PracticeRound False) ] [ icon "mix", span [] [ text "Mixed practice" ] ]


info : Html Msg
info =
    mini "Course and saved progress" (Open (About "")) "info"


brand : Html Msg
brand =
    link (Tree 0 False) [ class "brand mapbrand" ] [ Icon.logo, text "Proofs in Elm" ]


top : Model -> Bool -> Html Msg
top model map =
    let
        item =
            State.current model

        count =
            number (List.length Catalogue.all)

        theme =
            if model.progress.night then
                "day"

            else
                "night"
    in
    el "topnav"
        [ if map then
            empty

          else
            button [ class "mini opener", aria "Show course menu", attr "aria-controls" "sidebar", attr "aria-expanded" (bool model.menu), onClick (Menu True) ] [ icon "menu" ]
        , div [ id "crumb" ]
            (if map then
                [ brand ]

             else
                [ span [ class "where" ] [ text item.group ], H.i [] [], span [] [ text ("Lesson " ++ number item.number ++ " of " ++ count) ] ]
            )
        , el "flex tools"
            [ if map then
                div [ id "treeTools" ] [ mini "Find a lesson or term" (Open (Search "")) "search", mixButton, info ]

              else
                link (Tree 0 False) [ class "branchLink", aria "Skill tree" ] [ icon "tree", text "Skill tree" ]
            , button [ class "mini", id "theme", aria "Change appearance", A.title ("Use " ++ theme ++ " colours"), onClick Night ] [ icon theme ]
            ]
        ]


sidebar : Model -> Html Msg
sidebar model =
    let
        active =
            State.current model

        count items =
            items |> List.filter (\l -> Set.member l.number model.earned) |> List.length

        progress ( _, items ) =
            let
                width =
                    toFloat (100 * count items) / toFloat (List.length items)
            in
            span [] [ H.i [ A.style "width" (String.fromFloat width ++ "%") ] [] ]

        row item =
            link (Learn item.number "")
                (class "row"
                    :: (if item.number == active.number then
                            [ attr "aria-current" "page" ]

                        else
                            []
                       )
                )
                [ dot model item, span [] [ text item.title ] ]

        group ( name, items ) =
            H.details (opened (name == active.group))
                (H.summary [] [ icon "next", span [] [ text name ], span [ class "count" ] [ text (number (count items) ++ "/" ++ number (List.length items)) ] ]
                    :: List.map row items
                )
    in
    H.aside [ id "sidebar", aria "Course" ]
        [ div [ id "sHead" ]
            [ el "flex spread" [ brand, button [ class "mini closer", aria "Close course menu", onClick (Menu False) ] [ icon "x" ] ]
            , div [ id "progress" ]
                [ text (number (Set.size model.earned) ++ " of " ++ number (List.length Catalogue.all) ++ " skills complete"), el "meter" (List.map progress Catalogue.groups) ]
            , link (Tree 0 False) [ class "treeNav" ] [ span [] [ icon "tree", text "Skill tree & goals" ], icon "next" ]
            , button [ class "find", onClick (Open (Search "")) ] [ icon "search", text "Find a lesson or term", H.kbd [] [ text "/" ] ]
            ]
        , H.nav [ id "outline", aria "Lesson index" ] (List.map group Catalogue.groups)
        , el "sidefoot" [ mixButton, info ]
        ]


resultLink : Model -> Lesson -> Html Msg
resultLink model item =
    link (Learn item.number "") [ class "res" ] [ dot model item, span [] [ text item.title ], H.small [] [ text ("Lesson " ++ number item.number) ] ]


search : Model -> String -> List (Html Msg)
search model input =
    let
        term =
            String.trim input |> String.toLower

        matches value =
            String.contains term (String.toLower value)

        lessonMatch item =
            List.any matches [ item.heading, item.title, item.slug, item.need, item.code, item.rule, item.explanation, item.situation ] || term == number item.number

        byName item =
            if term == number item.number then
                0

            else if matches item.title then
                1

            else
                2

        word entry =
            link (Learn entry.lesson "")
                [ class "lookup" ]
                [ code entry.term, span [] (format entry.meaning), icon "next" ]

        words =
            if term == "" then
                []

            else
                Glossary.all
                    |> List.filter (\entry -> matches entry.term)
                    |> List.sortBy
                        (\entry ->
                            if String.toLower entry.term == term then
                                0

                            else
                                1
                        )

        items =
            List.filter lessonMatch Catalogue.all |> List.sortBy byName

        results =
            if List.isEmpty items && List.isEmpty words then
                [ para "No match. Try a lesson number, a symbol or an Elm name." ]

            else
                List.map (resultLink model) items
    in
    [ el "searchbox" [ H.input [ A.type_ "search", id "find", A.value input, onInput (Search >> Open), aria "Find a lesson or term", A.placeholder "Search for a skill, name or symbol", A.autocomplete False ] [] ]
    , if term == "" then
        div [ id "terms" ] (List.map (\s -> action "plain" (Open (Search s)) s) [ "claim", "refl", "∀", "rewrite", "induct", "when", "⊢", "⇒", "certificate" ])

      else
        el "definitions" (List.map word words)
    , div [ id "results" ] results
    ]


about : Model -> String -> List (Html Msg)
about model message =
    [ para "Learn to turn a requirement into a claim, prove it for every input it covers and explain exactly what elm-prove checked."
    , para "Pick a goal on the skill tree. **Example** walks through the code and explains the terms. In **Your turn**, answer one question about that example and one about a new situation. You can start with either. Seven lessons also ask you to finish a proof."
    , H.h3 [] [ text "Your progress" ]
    , para ("You’ve completed **" ++ number (Set.size model.earned) ++ " of " ++ number (List.length Catalogue.all) ++ "** skills including their prerequisites.")
    , para
        (if model.storage then
            "Progress is saved in this browser. Download a copy to take it to another device. Importing merges the completed work."

         else
            "Use a download to keep your progress. This browser can’t save it here."
        )
    , el "tools" [ action "primary" Export "Download progress", action "" Import "Import progress", action "plain" (Open Reset) "Reset progress" ]
    , if message == "" then
        empty

      else
        div [ class "notice", attr "role" "status" ] [ text message ]
    , H.h3 [] [ text "What runs here" ]
    , para "The course and the checker are Elm programs. The examples run locally. No proof, answer or progress file is sent anywhere."
    , H.details [] [ H.summary [] [ text "Licences" ], H.pre [ class "trace-report" ] [ text Labs.licences ] ]
    ]


mixed : Model -> Round -> List (Html Msg)
mixed model session =
    let
        total =
            List.length session.ids

        missed =
            List.reverse session.missed |> List.map Catalogue.get

        done =
            session.index + 1 == total
    in
    case List.drop session.index session.ids |> List.head of
        Nothing ->
            if total == 0 then
                [ para "Finish a lesson to practise it with a new question. You can also try a mix from the whole course."
                , el "tools" [ action "primary" (PracticeRound True) "Try the whole course", action "" (Open Closed) "Back" ]
                ]

            else
                [ para ("You answered **" ++ number (total - List.length missed) ++ " out of " ++ number total ++ "** on the first try.")
                , if List.isEmpty missed then
                    empty

                  else
                    H.h3 [] [ text "Worth another look" ]
                , el "treelist" (List.map (resultLink model) missed)
                , el "tools" [ action "primary" (Open Closed) "Back to the course", action "" (PracticeRound session.all) "Another round" ]
                ]

        Just n ->
            [ div [ id "mixbody" ]
                [ H.small [] [ text (number (session.index + 1) ++ " of " ++ number total) ]
                , Study.question model.seed (Catalogue.get n) Mixed False session.answer
                , if session.answer == Nothing then
                    empty

                  else
                    el "tools"
                        [ action "primary"
                            NextReview
                            (if done then
                                "See results"

                             else
                                "Next question"
                            )
                        , lesson n "See the explanation"
                        ]
                ]
            ]


dialog : Model -> Html Msg
dialog model =
    let
        ( title, body ) =
            case model.dialog of
                Closed ->
                    ( "", [] )

                Search input ->
                    ( "Find a lesson or term", search model input )

                About note ->
                    ( "Proofs in Elm", about model note )

                Reset ->
                    ( "Reset saved progress?"
                    , [ para "This clears the workshop progress saved here. Previously downloaded copies will still work."
                      , el "tools" [ action "primary" (Open Closed) "Keep progress", action "" Export "Download first", action "" Clear "Clear saved progress" ]
                      ]
                    )

                Practice session ->
                    ( if session.index > 0 && session.index == List.length session.ids then
                        "Your practice round"

                      else
                        "Mixed practice"
                    , mixed model session
                    )
    in
    H.node "dialog"
        [ id "dialog", attr "aria-labelledby" "dTitle" ]
        [ el "dialog-head flex spread" [ H.h2 [ id "dTitle" ] [ text title ], mini "Close dialog" (Open Closed) "x" ]
        , div [ id "dBody" ] body
        ]
