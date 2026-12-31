module Course.View.Home exposing (view)

{-| The front page: what the course is for, then the tree.
-}

import Course.Figure as Figure exposing (Mark(..), Shape, Tone(..))
import Course.Icon as Icon
import Course.Layout as Layout
import Course.Skill exposing (Branch(..))
import Course.Tree as Tree
import Course.Types exposing (Model, Msg(..))
import Course.View.Figure
import Course.View.Tree as TreeView
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events
import Set


view : Model -> Html Msg
view model =
    Html.div [ Attr.class "home" ]
        [ hero model
        , goals
        , Html.section [ Attr.class "map", Attr.id "tree" ]
            [ Html.div [ Attr.class "map-head" ]
                [ Html.h2 [] [ Html.text "The skill tree" ]
                , Html.p []
                    [ Html.text "The card at the top is the main skill. Under it is everything it stands on, broken down until only Elm is left. Start on the ground and climb. The small word on a card is the name or symbol that card teaches." ]
                , TreeView.legend
                , if Layout.width * scale model.width > room model.width then
                    Html.p [ Attr.class "map-hint" ]
                        [ Html.text "The tree is wider than this screen. Swipe sideways to see the rest of it." ]

                  else
                    Html.text ""
                ]
            , Html.div [ Attr.class "map-scroll" ]
                [ TreeView.view
                    { mastered = model.mastered
                    , hover = model.hover
                    , current = Nothing
                    , fresh = model.fresh
                    , scale = scale model.width
                    , compact = False
                    }
                , Html.div
                    [ Attr.class "ground", Attr.style "width" (String.fromFloat (Layout.width * scale model.width) ++ "px") ]
                    [ Html.text "Ground level: Elm you already know" ]
                ]
            , Html.p [ Attr.class "map-foot" ]
                [ Html.text "Progress is kept in this browser. "
                , Html.button [ Attr.class "link", Events.onClick Forgot ] [ Html.text "Start over" ]
                , Html.text ". Or leaf through "
                , Html.a [ Attr.class "link", Attr.href "#every-picture" ] [ Html.text "every picture in the course" ]
                , Html.text "."
                ]
            ]
        , reasons
        ]


{-| Fit the tree to the board it is pinned to, as long as that leaves its
labels readable. Where it would not, the tree keeps a readable size and the
board scrolls sideways.
-}
scale : Int -> Float
scale windowWidth =
    let
        fit =
            room windowWidth / Layout.width
    in
    if fit >= 0.72 then
        min 1.1 fit

    else
        0.8


{-| How wide a tree the board can show in a window this wide. The numbers are
the ones the stylesheet gives `.map`, `.map-scroll` and the page's gutter, and
a little is kept back for a scroll bar down the side of the window.
-}
room : Int -> Float
room windowWidth =
    let
        ( gutter, padding ) =
            if windowWidth <= 640 then
                ( 16, 8 )

            else
                ( 24, 20 )
    in
    toFloat (min windowWidth 1520 - 2 * gutter - 2 * padding - 2 - 16)


hero : Model -> Html Msg
hero model =
    let
        done =
            Set.size model.mastered
    in
    Html.section [ Attr.class "hero" ]
        [ Html.div [ Attr.class "hero-words" ]
            [ Html.h1 [] [ Html.text "Formal verification, from the ground up" ]
            , Html.p [ Attr.class "lede" ]
                [ Html.text "A test checks the inputs you thought of. A proof covers all of them. This skill tree takes you there from the Elm you know." ]
            , Html.div [ Attr.class "start" ]
                [ case Tree.next model.mastered of
                    Just id ->
                        Html.a
                            [ Attr.class ("button button-primary button-big " ++ TreeView.branchClass (Tree.meta id).branch)
                            , Attr.href ("#" ++ Tree.slug id)
                            ]
                            [ Icon.play
                            , Html.text
                                ((if done == 0 then
                                    "Start: "

                                  else
                                    "Continue: "
                                 )
                                    ++ (Tree.meta id).title
                                )
                            ]

                    Nothing ->
                        Html.span [ Attr.class "start-done" ] [ Html.text "Every skill mastered." ]
                , Html.button [ Attr.class "button button-big", Events.onClick (Sought "tree") ]
                    [ Html.text "See the skill tree" ]
                ]
            ]
        , Html.div [ Attr.class "hero-art" ]
            [ Course.View.Figure.drawing 600 330 "Six stacks of blocks in a row that goes on for ever. Tests ticked three of them. A proof covers the whole row." heroArt ]
        ]


{-| The course in one picture: a test settles the stacks you tried, a proof
settles every stack there is.
-}
heroArt : List Shape
heroArt =
    let
        ground =
            226

        pile x colours =
            colours
                |> List.indexedMap
                    (\index colour ->
                        Figure.tile x (ground - toFloat (index + 1) * 30) 62 27 ""
                            |> Figure.tone colour
                            |> Figure.solid
                    )
                |> Figure.group

        top count =
            ground - toFloat count * 30 - 18
    in
    [ pile 26 [ Blue ]
    , pile 106 [ Green, Orange, Blue ]
    , pile 186 [ Purple, Green ]
    , pile 266 [ Orange, Blue, Purple, Green ]
    , pile 346 [ Blue ]
    , pile 426 [ Green, Purple, Orange ]
    , Figure.line [ ( 14, ground ), ( 586, ground ) ] |> Figure.tone Grey
    , Figure.mark Dots 540 (ground - 16) |> Figure.large
    , Figure.mark Check 57 (top 1)
    , Figure.mark Check 217 (top 2)
    , Figure.mark Check 297 (top 4)
    , Figure.mark Query 137 (top 3)
    , Figure.mark Query 377 (top 1)
    , Figure.mark Query 457 (top 3)
    , Figure.note 22 30 "a test settles the stacks you tried"
    , Figure.arrow ( 60, 44 ) ( 57, top 1 - 14 ) |> Figure.bend -10 |> Figure.tone Green
    , Figure.arrow ( 150, 44 ) ( 212, top 2 - 14 ) |> Figure.bend 8 |> Figure.tone Green
    , Figure.arrow ( 262, 38 ) ( 296, top 4 - 14 ) |> Figure.bend 6 |> Figure.tone Green
    , Figure.line [ ( 14, 240 ), ( 14, 250 ), ( 586, 250 ), ( 586, 240 ) ] |> Figure.tone Green
    , Figure.seal 44 290 24
    , Figure.mark Check 44 290 |> Figure.large
    , Figure.words 82 280 "a proof settles every stack there is" |> Figure.bold |> Figure.large
    , Figure.words 82 304 "the ones you tried, and all the ones you did not"
    ]


{-| What the course is for. The four goals are the four branches of the tree,
in the tree's own colours and in the order the tree stands them in, so the row
of goals reads as the heading of the tree under it.
-}
goals : Html msg
goals =
    Html.section [ Attr.class "goals" ]
        [ Html.h2 [] [ Html.text "What you will be able to do" ]
        , Html.ul []
            [ goal Stating "Say exactly what a proof claims, and write claims of your own that cover every input."
            , goal Proving "Prove them step by step: by running the code, by cases, by induction, or by search."
            , goal Bounding "Run elm-prove on a project, read every line it prints, and say what a PASS covers."
            , goal Trusting "Explain why a ✓ from elm-prove can be believed, and name the few files that belief rests on."
            ]
        ]


goal : Branch -> String -> Html msg
goal branch promise =
    Html.li [ Attr.class ("goal " ++ TreeView.branchClass branch) ]
        [ Html.span [ Attr.class "goal-icon" ] [ Icon.branch branch ]
        , Html.strong [] [ Html.text (Tree.branchName branch) ]
        , Html.span [] [ Html.text promise ]
        ]


{-| Why bother, and how the course goes about it. Under the tree: the tree is
what the page is for.
-}
reasons : Html msg
reasons =
    Html.section [ Attr.class "reasons" ]
        [ reason "Why it is worth it"
            [ "Types make impossible states impossible. Proofs do the same for behaviour: \"a finished operation never restarts\" stops being a hope and becomes a checked fact."
            , "A proof is checked on every build, like a test, and unlike a test it cannot miss the case nobody thought of."
            , "When code gets written faster than it can be reviewed, a proof is a reviewer that cannot be talked round."
            ]
        , reason "How the course works"
            [ "Every card is one idea, explained with one example and one picture. Nothing is used before the card that teaches it."
            , "A skill opens once the skills it stands on are mastered."
            , "You master a skill by doing it: a few questions or a live proof. Every example runs in the real elm-prove, compiled into this page."
            ]
        ]


reason : String -> List String -> Html msg
reason title items =
    Html.div [ Attr.class "reason" ]
        [ Html.h2 [] [ Html.text title ]
        , Html.ul [] (List.map (\item -> Html.li [] [ Html.text item ]) items)
        ]
