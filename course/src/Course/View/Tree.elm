module Course.View.Tree exposing (branchClass, legend, mark, view)

{-| The skill tree: one card per skill, one line per prerequisite. The main
skill sits at the top; what it stands on hangs below it, down to the ground.
-}

import Course.Icon as Icon
import Course.Layout as Layout
import Course.Skill exposing (Branch(..), SkillId(..))
import Course.Tree as Tree exposing (Status(..))
import Course.Types exposing (Msg(..))
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events
import Set exposing (Set)
import Svg exposing (Svg)
import Svg.Attributes as SvgAttr


type alias Config =
    { mastered : Set String
    , hover : Maybe SkillId
    , current : Maybe SkillId
    , fresh : List SkillId
    , scale : Float
    , compact : Bool
    }


view : Config -> Html Msg
view config =
    let
        focus =
            case config.hover of
                Just id ->
                    Just id

                Nothing ->
                    config.current
    in
    Html.div
        [ Attr.class "tree-fit"
        , Attr.style "width" (px (Layout.width * config.scale))
        , Attr.style "height" (px (Layout.height * config.scale))
        ]
        [ Html.div
            [ Attr.classList [ ( "tree", True ), ( "tree-compact", config.compact ) ]
            , Attr.style "width" (px Layout.width)
            , Attr.style "height" (px Layout.height)
            , Attr.style "transform" ("scale(" ++ String.fromFloat config.scale ++ ")")
            ]
            (List.map band Layout.bands
                ++ (lines config focus :: List.map (card config focus) Tree.all)
            )
        ]


band : Layout.Band -> Html Msg
band item =
    Html.div
        [ Attr.class ("band " ++ branchClass item.branch)
        , Attr.style "left" (px item.box.x)
        , Attr.style "top" (px item.box.y)
        , Attr.style "width" (px item.box.width)
        , Attr.style "height" (px item.box.height)
        ]
        [ Html.span [ Attr.class "band-name" ] [ Icon.branch item.branch, Html.text (Tree.branchName item.branch) ] ]


lines : Config -> Maybe SkillId -> Html Msg
lines config focus =
    Svg.svg
        [ SvgAttr.class "tree-lines"
        , SvgAttr.width (String.fromFloat Layout.width)
        , SvgAttr.height (String.fromFloat Layout.height)
        , SvgAttr.viewBox ("0 0 " ++ String.fromFloat Layout.width ++ " " ++ String.fromFloat Layout.height)
        ]
        (Layout.edges
            |> List.sortBy (\edge -> edgeRank config focus edge)
            |> List.map (line config focus)
        )


{-| Lines touching the skill in focus are drawn last, on top of the others.
-}
edgeRank : Config -> Maybe SkillId -> Layout.Edge -> Int
edgeRank config focus edge =
    if focus == Just edge.from || focus == Just edge.to then
        2

    else if Tree.status config.mastered edge.from == Mastered then
        1

    else
        0


line : Config -> Maybe SkillId -> Layout.Edge -> Svg Msg
line config focus edge =
    let
        walked =
            Tree.status config.mastered edge.from == Mastered

        sameBranch =
            (Tree.meta edge.from).branch == (Tree.meta edge.to).branch || edge.to == Understand
    in
    Svg.path
        [ SvgAttr.d edge.path
        , SvgAttr.class
            ([ ( "line", True )
             , ( branchClass (Tree.meta edge.from).branch, True )
             , ( "line-walked", walked )
             , ( "line-cross", not sameBranch )
             , ( "line-lit", focus == Just edge.from || focus == Just edge.to )
             ]
                |> List.filter Tuple.second
                |> List.map Tuple.first
                |> String.join " "
            )
        ]
        []


card : Config -> Maybe SkillId -> SkillId -> Html Msg
card config focus id =
    let
        meta =
            Tree.meta id

        box =
            Layout.box id

        state =
            Tree.status config.mastered id

        near =
            case focus of
                Just other ->
                    other == id || List.member id (Tree.meta other).needs || List.member other meta.needs

                Nothing ->
                    False
    in
    Html.a
        [ Attr.href ("#" ++ Tree.slug id)
        , Attr.classList
            [ ( "card", True )
            , ( branchClass meta.branch, True )
            , ( statusClass state, True )
            , ( "card-summit", id == Understand )
            , ( "card-goal", isGoal id )
            , ( "card-near", near )
            , ( "card-current", config.current == Just id )
            , ( "card-fresh", List.member id config.fresh )
            ]
        , Attr.style "left" (px box.x)
        , Attr.style "top" (px box.y)
        , Attr.style "width" (px box.width)
        , Attr.style "height" (px box.height)
        , Attr.title (statusWords state ++ ": " ++ meta.promise)
        , Events.onMouseEnter (Hovered (Just id))
        , Events.onMouseLeave (Hovered Nothing)
        ]
        [ Html.span [ Attr.class "card-icon" ] [ Icon.skill id ]
        , Html.span [ Attr.class "card-title" ] [ Html.text meta.title ]
        , Html.span [ Attr.class "card-state" ] [ mark state ]
        , case meta.tag of
            Just tag ->
                Html.span [ Attr.class "card-tag" ] [ Html.text tag ]

            Nothing ->
                Html.text ""
        ]


{-| The four skills directly under the main skill are the first level of the
breakdown.
-}
isGoal : SkillId -> Bool
isGoal id =
    List.member id (Tree.meta Understand).needs


mark : Status -> Html msg
mark state =
    Svg.svg [ SvgAttr.viewBox "0 0 16 16", SvgAttr.width "14", SvgAttr.height "14", SvgAttr.class "mark" ]
        [ case state of
            Mastered ->
                Svg.path [ SvgAttr.d "M3 8.5l3.2 3.2L13 4.8", SvgAttr.class "mark-stroke" ] []

            Ready ->
                Svg.path [ SvgAttr.d "M5 3.2v9.6l8-4.8z", SvgAttr.class "mark-fill" ] []

            Locked _ ->
                Svg.path [ SvgAttr.d "M4.5 7.5v-2a3.5 3.5 0 017 0v2M3.5 7.5h9v6h-9z", SvgAttr.class "mark-stroke" ] []
        ]


legend : Html msg
legend =
    Html.ul [ Attr.class "legend" ]
        [ Html.li [] [ Html.span [ Attr.class "legend-chip status-mastered" ] [ mark Mastered ], Html.text "Mastered" ]
        , Html.li [] [ Html.span [ Attr.class "legend-chip status-ready" ] [ mark Ready ], Html.text "Ready: everything it stands on is mastered" ]
        , Html.li [] [ Html.span [ Attr.class "legend-chip status-locked" ] [ mark (Locked []) ], Html.text "Locked: a skill it stands on is not mastered yet (you can peek anyway)" ]
        , Html.li [] [ sample "line", Html.text "A skill stands on the one below it" ]
        , Html.li [] [ sample "line line-cross", Html.text "Dotted: on one in another branch" ]
        ]


{-| A short stretch of line, drawn the way the tree draws it.
-}
sample : String -> Html msg
sample class =
    Svg.svg
        [ SvgAttr.class "legend-line"
        , SvgAttr.width "30"
        , SvgAttr.height "10"
        , SvgAttr.viewBox "0 0 30 10"
        ]
        [ Svg.line
            [ SvgAttr.class class
            , SvgAttr.x1 "1"
            , SvgAttr.y1 "5"
            , SvgAttr.x2 "29"
            , SvgAttr.y2 "5"
            ]
            []
        ]


branchClass : Branch -> String
branchClass branch =
    case branch of
        Stating ->
            "branch-state"

        Proving ->
            "branch-prove"

        Bounding ->
            "branch-bound"

        Trusting ->
            "branch-trust"

        Summit ->
            "branch-summit"


statusClass : Status -> String
statusClass state =
    case state of
        Mastered ->
            "status-mastered"

        Ready ->
            "status-ready"

        Locked _ ->
            "status-locked"


statusWords : Status -> String
statusWords state =
    case state of
        Mastered ->
            "Mastered"

        Ready ->
            "Ready"

        Locked _ ->
            "Locked"


px : Float -> String
px value =
    String.fromFloat value ++ "px"
