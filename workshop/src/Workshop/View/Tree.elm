module Workshop.View.Tree exposing (page)

import Dict
import Html as H exposing (Attribute, Html, button, div, span, text)
import Html.Attributes as A exposing (class, id, style)
import Html.Events as Events exposing (onClick)
import Set
import Svg
import Svg.Attributes as S
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lesson)
import Workshop.Progress as Progress
import Workshop.State exposing (Model, Msg(..), Page(..))
import Workshop.Undo as Undo
import Workshop.View.Common exposing (..)
import Workshop.View.Lab as Lab
import Workshop.View.Study exposing (skillState)


type alias Goal =
    { n : Int, name : String, purpose : String }


goals : List Goal
goals =
    [ Goal 16 "Keep Undo working" "Save an edit, take it back and keep every earlier draft."
    , Goal 28 "Load older drafts" "Import an empty backup without losing today’s work."
    , Goal 39 "Handle late retries" "Keep a cancelled upload from starting again."
    , Goal 42 "Stop a runaway loop" "Show a merge finishes even when one input gets longer."
    , Goal 48 "Trust the draft count" "Prove two histories add up. Check which arithmetic applies."
    , Goal 69 "Check the checker" "Trace a green tick back to the exact claim and rules."
    ]


counts : Model -> List Lesson -> ( Int, Int )
counts model items =
    ( List.length (List.filter (\l -> Set.member l.number model.earned) items), List.length items )


outcomes : Model -> Bool -> Html Msg
outcomes model up =
    let
        one goal =
            let
                ( done, total ) =
                    counts model (Catalogue.route goal.n)

                badge =
                    if done == total then
                        "Complete"

                    else if done > 0 then
                        number done ++ " of " ++ number total ++ " complete"

                    else
                        (if goal.n == 16 then
                            "First proof · "

                         else
                            ""
                        )
                            ++ number total
                            ++ " skills"
            in
            link (Tree goal.n up)
                [ A.classList [ ( "goalChoice", True ), ( "recommended", goal.n == 16 ), ( "mastered", done == total ) ] ]
                [ H.small [] [ text badge, icon "tree" ], H.strong [] [ text goal.name ], span [] [ text goal.purpose ] ]
    in
    H.nav [ class "outcomes", aria "Choose what to prove" ]
        [ el "courseResult" [ span [] [ text "Write a proof in Elm and explain what it guarantees" ] ]
        , el "goalChoices" (List.map one goals)
        ]


demo : Model -> Html Msg
demo model =
    let
        count =
            model.clicks

        run pop =
            List.foldl (\_ doc -> pop doc) (Undo.expected 2) (List.range 1 count)

        original =
            run Undo.original

        changed =
            run Undo.undo

        row label doc lost =
            el
                (if lost then
                    "editorRow lost"

                 else
                    "editorRow"
                )
                [ span [ class "editorLabel" ] [ text label ]
                , span [ class "docValue" ] [ text doc.title, H.i [] [] ]
                , el "docHistory"
                    (if List.isEmpty doc.history then
                        [ span [ class "emptyDraft" ] [ text "Empty" ] ]

                     else
                        List.intersperse (span [ class "trailArrow" ] [ text "→" ]) (List.map (\name -> H.code [] [ text name ]) doc.history)
                    )
                ]

        explanation =
            case count of
                0 ->
                    "A teammate changed the Undo code. Try the old and new versions on the same document."

                1 ->
                    "Both show Draft. Only the original still remembers Idea."

                _ ->
                    "The original gets back to Idea. The changed version is stuck on Draft."
    in
    H.section [ class "undoBoard", aria "Try two versions of Undo" ]
        [ el "demoLead" [ H.strong [] [ text "Idea → Draft → Final" ], span [] [ text "Try Undo twice." ] ]
        , div [ class "demoEditor", attr "aria-live" "polite" ]
            [ el "editorHeader" [ span [] [ text "Version" ], span [] [ text "Title" ], span [] [ text "Saved titles" ] ]
            , row "Original" original False
            , row "After edit" changed (changed /= original)
            ]
        , el "controls"
            [ button [ class "primary undoGo", onClick (UndoClicks (count + 1)), A.disabled (count >= 2) ] [ icon "undo", text "Undo" ]
            , button [ class "plain undoReset", onClick (UndoClicks 0), A.disabled (count == 0) ] [ icon "reset", text "Reset" ]
            ]
        , H.p [ class "undoNote", attr "role" "status" ] [ text explanation ]
        , if count > 0 then
            Lab.demoCheck model

          else
            empty
        ]


study : Int -> Int -> String -> Html Msg
study target n label =
    button [ class "primary studyLink", onClick (StudyPath target n) ] [ text label, icon "arrow" ]


intro : Model -> Html Msg
intro model =
    let
        p =
            model.progress

        target =
            if p.branch /= 0 && not (Set.member p.branch model.earned) then
                p.branch

            else if Set.member 16 model.earned then
                0

            else
                16

        next =
            Progress.next model.earned target

        active =
            not (Dict.isEmpty p.lessons)

        resume =
            Catalogue.bySlug p.last |> Maybe.withDefault (Catalogue.get 1)

        call =
            if active then
                (if Set.member next.number model.earned then
                    "Review · "

                 else
                    "Continue · "
                )
                    ++ next.title

            else
                "Start with the bug report"
    in
    el "introGrid"
        [ el "whyProof"
            [ H.p [ class "eyebrow" ] [ text "Formal verification in Elm" ]
            , H.h1 [] [ text "How to check every Undo history with one proof" ]
            , para "Say you’re building a text editor. You want people to be able to undo as many edits as they’ve made. How do you check that when you can’t test every possible history?"
            , para "You need a reason the code works for **any number of edits**. You’ll write that reasoning down as a proof and use **elm-prove** to check it."
            , para "Let’s start with two changes to a document title."
            , el "tools"
                [ study target next.number call
                , if resume.number /= next.number && (active || resume.number /= 1) then
                    link (Learn resume.number "") [ class "link studyLink" ] [ text ("Reopen lesson " ++ number resume.number) ]

                  else
                    tree 16 True "First proof path"
                ]
            ]
        , demo model
        ]


branch : Model -> Int -> Bool -> Html Msg
branch model target up =
    let
        item =
            Catalogue.get target

        next =
            Progress.next model.earned target

        done =
            Set.member target model.earned

        first =
            next.number == 1
    in
    el "branchIntro"
        [ tree 0 up "All goals and branches"
        , H.h1 [] (format item.heading)
        , para item.situation
        , para item.need
        , el "tools"
            [ study target
                next.number
                (if done then
                    "Review this proof"

                 else
                    (if first then
                        "Start · "

                     else
                        "Continue · "
                    )
                        ++ next.title
                )
            , if target == next.number then
                empty

              else
                link (Learn target "") [ class "branchLink" ] [ text "Preview the goal", icon "next" ]
            ]
        ]


type alias Position =
    { n : Int, x : Int, y : Int, wide : Bool }


dependencies : Int -> List Int
dependencies n =
    if n == 0 then
        List.map .number Catalogue.roots

    else
        (Catalogue.get n).needs


levels : Int -> List Lesson -> List (List Int)
levels target items =
    if target == 0 then
        [ 0 ] :: Catalogue.rows

    else
        let
            descend l depths =
                let
                    next =
                        1 + Maybe.withDefault 0 (Dict.get l.number depths)

                    add n =
                        Dict.update n (\old -> Just (max next (Maybe.withDefault 0 old)))
                in
                List.foldl add depths l.needs

            depth =
                List.foldr descend (Dict.singleton target 0) items

            addRow n row groups =
                Dict.update row (\old -> Just (n :: Maybe.withDefault [] old)) groups
        in
        Dict.foldr addRow Dict.empty depth |> Dict.values


layout : Int -> Bool -> List Lesson -> ( Int, Int, List Position )
layout target up items =
    let
        base =
            levels target items

        ordered =
            if up then
                List.reverse base

            else
                base

        columns =
            List.map List.length ordered |> List.maximum |> Maybe.withDefault 1

        place level row =
            let
                xs =
                    if row == [ 0 ] then
                        row

                    else
                        List.filter ((/=) 0) row

                alone =
                    List.length xs == 1

                build index n =
                    let
                        wide =
                            alone && (target /= 0 || n < 3)

                        x =
                            if wide then
                                columns * 100

                            else if target == 0 then
                                index * 200 + 100

                            else if alone then
                                columns * 100

                            else
                                100 + round (toFloat (index * (columns - 1)) / toFloat (List.length xs - 1)) * 200
                    in
                    if n /= 0 || row == [ 0 ] then
                        Just (Position n x (level * 156 + 78) wide)

                    else
                        Nothing
            in
            List.indexedMap build row |> List.filterMap identity
    in
    ( columns, 156 * List.length base, List.indexedMap place ordered |> List.concat )


edges : Model -> Int -> Int -> List Position -> Html Msg
edges model cols height positions =
    let
        coords =
            List.map (\p -> ( p.n, p )) positions |> Dict.fromList

        point x y =
            number x ++ " " ++ number y

        draw a b =
            let
                dir =
                    if a.y < b.y then
                        1

                    else
                        -1

                first =
                    a.y + dir * 78

                last =
                    b.y - dir * 78

                edge =
                    if a.x < b.x then
                        (a.x // 200 + 1) * 200

                    else
                        (a.x // 200) * 200

                centerline =
                    if first == last then
                        ""

                    else
                        " H " ++ number edge ++ " V " ++ number last

                path =
                    "M " ++ point a.x a.y ++ " V " ++ number first ++ centerline ++ " H " ++ number b.x ++ " V " ++ number b.y

                color =
                    if model.hover == Just a.n || model.hover == Just b.n then
                        "lit"

                    else if Set.member b.n model.earned then
                        "passed"

                    else
                        ""
            in
            Svg.path [ S.d path, S.class color, attr "vector-effect" "non-scaling-stroke", attr "data-edge" (number a.n ++ "-" ++ number b.n) ] []

        from a =
            dependencies a.n |> List.filterMap (\n -> Dict.get n coords) |> List.map (draw a)
    in
    Svg.svg [ S.class "branches", S.viewBox ("0 0 " ++ number (cols * 200) ++ " " ++ number height), S.preserveAspectRatio "none", attr "aria-hidden" "true" ] (List.concatMap from positions)


nodeId : Int -> String
nodeId n =
    "skill-" ++ number n


node : Model -> Int -> Bool -> Int -> List (Attribute Msg) -> Html Msg
node model target up n attrs =
    let
        item =
            Catalogue.get n

        ( state, badge ) =
            skillState model item

        lit =
            case model.hover of
                Nothing ->
                    False

                Just other ->
                    List.member other (dependencies n) || List.member n (dependencies other)

        extra =
            if lit then
                " adjacent"

            else
                ""

        branches =
            "Trace the skills for " ++ item.title

        clickable =
            n /= 1 && n /= target

        treeButton =
            if clickable then
                link (Tree n up) [ class "focusBranch", aria branches, A.title branches ] [ icon "tree" ]

            else
                empty

        common =
            [ attr "data-node" (number n), id (nodeId n), attr "role" "listitem", Events.onMouseEnter (EnterNode (Just n)), Events.onMouseLeave (EnterNode Nothing) ]
    in
    if n == 0 then
        div (class ("knot courseRoot target" ++ extra) :: common ++ attrs) [ text "Understand and check a formal proof in this project" ]

    else
        div
            (class
                ("knot "
                    ++ state
                    ++ (if n == target then
                            " target"

                        else
                            ""
                       )
                    ++ extra
                )
                :: common
                ++ attrs
            )
            [ link (Learn n "")
                [ class "study", aria ("Lesson " ++ number n ++ ". " ++ item.title ++ ". " ++ badge), Events.onFocus (EnterNode (Just n)), Events.onBlur (EnterNode Nothing) ]
                [ H.small []
                    [ span [ class "stepNum" ] [ text (number n) ]
                    , text
                        (if n == target then
                            "Goal"

                         else
                            badge
                        )
                    , span [ class "nodestate" ]
                        [ if state == "done" then
                            icon "ok"

                          else
                            empty
                        ]
                    ]
                , span [] [ text item.title ]
                ]
            , treeButton
            ]


chart : Model -> Int -> Bool -> List Lesson -> Html Msg
chart model target up items =
    let
        ( columns, height, positions ) =
            layout target up items

        place p =
            node model
                target
                up
                p.n
                [ style "left" (String.fromFloat (toFloat p.x / (2 * toFloat columns)) ++ "%")
                , style "top" (number p.y ++ "px")
                , style "width"
                    (if p.wide then
                        "min(100%, 380px)"

                     else
                        "min(320px, calc(100% / " ++ number columns ++ " - 18px))"
                    )
                ]
    in
    div [ id "skillPlot", class "plot graph", style "height" (number height ++ "px"), attr "role" "list", aria "Connected skills" ]
        (edges model columns height positions :: List.map place positions)


mobile : Model -> Int -> Bool -> List Lesson -> Html Msg
mobile model target up items =
    let
        scope =
            Set.fromList (target :: List.map .number items)

        visit depth n seen =
            if Set.member n seen then
                ( seen, [ el "also" [ button [ class "plain", onClick (Jump (nodeId n)) ] [ icon "tree", text (Catalogue.get n).title ] ] ] )

            else
                let
                    branches =
                        if up then
                            Catalogue.children n |> List.map .number

                        else
                            dependencies n

                    kids =
                        List.filter (\kid -> Set.member kid scope) branches

                    single =
                        List.length kids == 1

                    step kid ( past, all ) =
                        let
                            ( next, part ) =
                                visit
                                    (if single then
                                        depth

                                     else
                                        depth + 1
                                    )
                                    kid
                                    past
                        in
                        ( next, all ++ part )

                    ( used, twigs ) =
                        List.foldl step ( Set.insert n seen, [] ) kids

                    label =
                        if n == 0 then
                            "Combine these"

                        else if up then
                            "Builds up to"

                        else
                            "Depends on"

                    child =
                        if List.isEmpty kids then
                            empty

                        else if single then
                            el "mchain" twigs

                        else
                            H.details (class "mbranch" :: opened (depth < 1))
                                [ H.summary [] [ text (label ++ " " ++ number (List.length kids) ++ " skills") ], el "mtwigs" twigs ]
                in
                ( used, [ node model target up n [], child ] )

        ( _, parts ) =
            visit 0
                (if up then
                    1

                 else
                    target
                )
                Set.empty
    in
    div [ class "mobilePlot", attr "role" "list", aria "Skill branches" ]
        (parts
            ++ (if up && target == 0 then
                    [ node model target up 0 [] ]

                else
                    []
               )
        )


page : Model -> Int -> Bool -> List (Html Msg)
page model target up =
    let
        items =
            Catalogue.route target

        first =
            Progress.next model.earned target

        ( done, total ) =
            counts model items

        direction flag label =
            link (Tree target flag)
                [ class
                    (if up == flag then
                        "orient active"

                     else
                        "orient"
                    )
                , attr "aria-current" (bool (up == flag))
                ]
                [ text label ]
    in
    [ if target == 0 then
        intro model

      else
        branch model target up
    , H.section [ id "fullTree", aria "Skill tree" ]
        [ el "plotHead flex spread"
            [ el "flex"
                [ H.h2 []
                    [ text
                        (if target == 0 then
                            "Skill tree"

                         else
                            "This branch"
                        )
                    ]
                , span [ class "mapCount" ] [ text (number done ++ " of " ++ number total ++ " complete") ]
                ]
            , div [ class "direction", attr "role" "group", aria "Tree direction" ] [ direction False "From the goal", direction True "From Elm" ]
            ]
        , if target == 0 then
            outcomes model up

          else
            empty
        , el "flex spread captionRow"
            [ span [ class "small" ]
                [ text
                    (if up then
                        "Each skill leads to the ones below it. "

                     else
                        "Follow the lines down to see what each skill needs. "
                    )
                , text "Select a name to study or "
                , icon "tree"
                , text " for its branch."
                ]
            , button [ class "plain", onClick (Jump (nodeId first.number)) ] [ icon "tree", text "Find my next skill" ]
            ]
        , div [ class "mapArea", id "nodeMap" ]
            [ if model.width <= 900 then
                mobile model target up items

              else
                chart model target up items
            , el
                (if up then
                    "elmFoot top"

                 else
                    "elmFoot"
                )
                [ H.strong [] [ text "You already know Elm" ], span [] [ text "Functions, custom types, pattern matching and tests." ] ]
            ]
        , el "treeEnd flex spread"
            [ study target
                first.number
                (if done == total then
                    "Review your goal"

                 else
                    "Start lesson " ++ number first.number
                )
            , action "plain" (Jump "lesson") "Back to the top"
            ]
        ]
    ]
