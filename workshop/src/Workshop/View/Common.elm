module Workshop.View.Common exposing (action, aria, attr, block, bool, code, dot, el, empty, format, icon, ink, lesson, link, mini, number, opened, para, select, switch, toggle, tree, wordList)

import Course.Highlight as Highlight exposing (Kind(..))
import Course.Inline as Inline exposing (Inline(..))
import Html as H exposing (Attribute, Html, button, div, span, text)
import Html.Attributes as A exposing (class)
import Html.Events as Events exposing (onClick)
import Json.Decode as D
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lesson)
import Workshop.Glossary as Glossary
import Workshop.Icon
import Workshop.Progress as Progress
import Workshop.State as State exposing (Model, Msg(..), Page(..))


attr : String -> String -> Attribute msg
attr =
    A.attribute


aria : String -> Attribute msg
aria =
    attr "aria-label"


bool : Bool -> String
bool flag =
    if flag then
        "true"

    else
        "false"


number : Int -> String
number =
    String.fromInt


empty : Html msg
empty =
    text ""


el : String -> List (Html msg) -> Html msg
el name =
    div [ class name ]


icon : String -> Html msg
icon name =
    Workshop.Icon.icon name 18


action : String -> Msg -> String -> Html Msg
action classes msg name =
    button [ class classes, onClick msg ] [ text name ]


mini : String -> Msg -> String -> Html Msg
mini label msg glyph =
    button [ class "mini", aria label, A.title label, onClick msg ] [ icon glyph ]


opened : Bool -> List (Attribute msg)
opened yes =
    if yes then
        [ attr "open" "" ]

    else
        []


toggle : Bool -> Msg -> String -> Html Msg
toggle on msg label =
    button [ class "toggle", attr "aria-pressed" (bool on), onClick msg ] [ text label ]


switch : List String -> Int -> (Int -> Msg) -> Html Msg
switch labels active send =
    if List.isEmpty labels then
        empty

    else
        el "tools choices" (List.indexedMap (\i label -> toggle (active == i) (send i) label) labels)


select : String -> List String -> Int -> (Int -> Msg) -> Html Msg
select label names active send =
    H.label [ class "small" ]
        [ text (label ++ " ")
        , H.select [ Events.onInput (String.toInt >> Maybe.withDefault 0 >> send) ]
            (List.indexedMap (\i name -> H.option [ A.value (number i), A.selected (active == i) ] [ text name ]) names)
        ]


link : Page -> List (Attribute Msg) -> List (Html Msg) -> Html Msg
link page attrs =
    let
        visit ctrl meta shift alt =
            if ctrl || meta || shift || alt then
                D.fail "Native link"

            else
                D.succeed ( Go page, True )

        click =
            D.map4 visit (D.field "ctrlKey" D.bool) (D.field "metaKey" D.bool) (D.field "shiftKey" D.bool) (D.field "altKey" D.bool) |> D.andThen identity
    in
    H.a (A.href (State.hash page) :: Events.preventDefaultOn "click" click :: attrs)


lesson : Int -> String -> Html Msg
lesson id label =
    link (Learn id "") [] [ text label ]


tree : Int -> Bool -> String -> Html Msg
tree id up label =
    link (Tree id up) [ class "branchLink" ] [ icon "tree", text label ]


dot : Model -> Lesson -> Html msg
dot model item =
    let
        ( state, description ) =
            case Progress.status item model.progress of
                Progress.Independent ->
                    ( "good", "Solved independently" )

                Progress.WithHelp ->
                    ( "help", "Completed with practice" )

                Progress.InProgress ->
                    ( "half", "Started" )

                Progress.New ->
                    ( "", "Not started" )
    in
    span [ class ("status " ++ state), A.title description, attr "role" "img", aria description ]
        [ if state == "good" then
            Workshop.Icon.icon "ok" 13

          else
            empty
        ]


ink : String -> List (Html msg)
ink source =
    let
        token piece =
            let
                style =
                    case piece.kind of
                        Keyword ->
                            "kw"

                        TypeName ->
                            "ctor"

                        ProofWord ->
                            "proof"

                        Definition ->
                            "fn"

                        Member ->
                            "fn"

                        Number ->
                            "num"

                        Literal ->
                            "text"

                        Comment ->
                            "comment"

                        Operator ->
                            "op"

                        _ ->
                            ""
            in
            if style == "" then
                text piece.text

            else
                span [ class ("elm-" ++ style) ] [ text piece.text ]
    in
    Highlight.tokens source |> List.map token


code : String -> Html msg
code source =
    H.code [] (ink source)


block : String -> Html msg
block source =
    if String.isEmpty source then
        empty

    else
        H.pre [ class "elm", A.tabindex 0 ] (ink source)


format : String -> List (Html msg)
format source =
    let
        draw part =
            case part of
                Code raw ->
                    code raw

                Text raw ->
                    text raw

                Strong raw ->
                    H.strong [] [ text raw ]

                Emphasis raw ->
                    H.em [] [ text raw ]
    in
    Inline.parse source |> List.map draw


para : String -> Html msg
para source =
    if source == "" then
        empty

    else
        H.p [] (format source)


wordList : Int -> String -> List Glossary.Entry -> Html Msg
wordList here key entries =
    let
        row entry =
            let
                item =
                    Catalogue.get entry.lesson

                label =
                    "Lesson " ++ number item.number ++ " · " ++ item.title

                term =
                    code entry.term
            in
            [ H.dt []
                [ if here == entry.lesson then
                    term

                  else
                    link (Learn item.number "") [ A.title label, aria (entry.term ++ ". " ++ label) ] [ term, Workshop.Icon.icon "next" 14 ]
                ]
            , H.dd [] (format entry.meaning)
            ]
    in
    if List.isEmpty entries then
        empty

    else
        H.details [ class "words", A.id key, attr "open" "" ]
            [ H.summary [] [ text "What the words mean", H.small [] [ text (number (List.length entries)) ] ]
            , H.dl [] (List.concatMap row entries)
            ]
