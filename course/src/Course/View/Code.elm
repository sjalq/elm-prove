module Course.View.Code exposing (block, editor, inline, output, printed, prose, quoted)

{-| Code on the page: highlighted read-only blocks, the live editor, and the
inline marks used in prose.
-}

import Course.Highlight as Highlight exposing (Kind(..))
import Course.Inline as Inline exposing (Inline(..))
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events
import Json.Decode as Decode exposing (Decoder)


prose : String -> List (Html msg)
prose source =
    Inline.parse source
        |> List.map
            (\piece ->
                case piece of
                    Text words ->
                        Html.text words

                    Code code ->
                        inline code

                    Strong words ->
                        Html.strong [] [ Html.text words ]

                    Emphasis words ->
                        Html.em [] [ Html.text words ]
            )


{-| A short piece of code stays on one line: `( 7, Empty )` broken after the
comma reads as two things. Longer pieces may wrap, or they would push a narrow
page sideways.
-}
inline : String -> Html msg
inline code =
    Html.code [ Attr.classList [ ( "inline", True ), ( "inline-short", String.length code <= 26 ) ] ]
        (if isMessage code || isOutput code || isFlag code || isTarget code || isPath code || isCommand code then
            [ Html.text code ]

         else
            spans code
        )


{-| Something the prover said, quoted in a sentence: "No contradiction found
in local hypotheses". It is English, so colouring its `in` as an Elm keyword
would be wrong. Elm code never is four plain words that open with a capital
and go on in lower case.
-}
isMessage : String -> Bool
isMessage code =
    case String.words code of
        first :: second :: _ :: _ :: _ ->
            String.all (\char -> Char.isAlpha char || char == ' ') code
                && String.all Char.isUpper (String.left 1 first)
                && String.all Char.isLower (String.left 1 second)
                && (String.length second >= 3)

        _ ->
            False


{-| A piece of what the prover printed, such as `[OK]`, `PASS (5/5 verified)`
or the `Goal:` label of a hole.
-}
isOutput : String -> Bool
isOutput code =
    [ "PASS", "UNPROVED", "FAIL", "[OK]", "[FAIL]", "Goal:", "Hypotheses" ]
        |> List.any (\opening -> String.startsWith opening code)


{-| A command line flag such as `--spec`. To the highlighter two dashes open
an Elm comment, and a flag in grey italics reads as unimportant.
-}
isFlag : String -> Bool
isFlag code =
    String.startsWith "--" code
        && (String.length code > 2)
        && String.all Char.isAlpha (String.slice 2 3 code)


{-| The name of a target, as it is typed after `--target=`. It is a word on the
command line, and `eco-native` is not a subtraction.
-}
isTarget : String -> Bool
isTarget code =
    List.member code [ "exact", "js", "eco-native" ]


{-| A file path such as `src/Prover/Check.elm`. The operators `/=` and `/\`
have a slash too, so every piece between slashes has to be a name.
-}
isPath : String -> Bool
isPath code =
    case String.split "/" code of
        _ :: _ :: _ ->
            String.split "/" code
                |> List.all
                    (\piece ->
                        not (String.isEmpty piece)
                            && String.all (\char -> Char.isAlphaNum char || List.member char [ '.', '-', '_' ]) piece
                    )

        _ ->
            False


{-| A shell command such as `node bin/elm-prove.js check examples/stack`.
-}
isCommand : String -> Bool
isCommand code =
    case String.words code of
        first :: _ :: _ ->
            List.member first [ "node", "elm-prove", "npm" ]

        _ ->
            False


block : String -> Html msg
block code =
    Html.pre [ Attr.class "code" ] [ Html.code [] (spans code) ]


{-| What the prover printed. It is not Elm, but its symbols deserve the same
care, so operators and names are coloured the same way.
-}
output : String -> Html msg
output text =
    Html.pre [ Attr.class "prover" ] [ Html.code [] (spans text) ]


{-| Code copied from the repository keeps the repository's line lengths, and
some of those lines are wider than the page. A scroll bar under the one line
that matters is a poor way to show it, so each line is its own box and folds
under itself, four columns further in than it starts.
-}
quoted : String -> Html msg
quoted code =
    Html.pre [ Attr.class "code code-folded" ]
        [ Html.code []
            (List.map2 Tuple.pair (String.lines code) (tokenLines (Highlight.tokens code))
                |> List.map (\( line, tokens ) -> folding line (List.map paint tokens))
            )
        ]


{-| What a command printed, folded the same way.
-}
printed : String -> List (Html msg)
printed text =
    String.lines text
        |> List.map (\line -> folding line [ Html.text line ])


folding : String -> List (Html msg) -> Html msg
folding line content =
    let
        hang =
            String.fromInt (String.length line - String.length (String.trimLeft line) + 4) ++ "ch"
    in
    Html.span
        [ Attr.class "code-line"
        , Attr.style "padding-left" hang
        , Attr.style "text-indent" ("-" ++ hang)
        ]
        content


{-| The tokens of a piece of code, line by line. A comment or a run of
spaces may hold line breaks, so a token can end up on several lines.
-}
tokenLines : List Highlight.Token -> List (List Highlight.Token)
tokenLines tokens =
    tokens
        |> List.foldl
            (\token ( done, current ) ->
                case String.split "\n" token.text of
                    [] ->
                        ( done, current )

                    first :: rest ->
                        rest
                            |> List.foldl
                                (\piece ( finished, line ) -> ( List.reverse line :: finished, [ { token | text = piece } ] ))
                                ( done, { token | text = first } :: current )
            )
            ( [], [] )
        |> (\( done, current ) -> List.reverse (List.reverse current :: done))


spans : String -> List (Html msg)
spans code =
    Highlight.tokens code
        |> List.map paint


paint : Highlight.Token -> Html msg
paint token =
    case token.kind of
        Space ->
            Html.text token.text

        kind ->
            Html.span [ Attr.class (kindClass kind) ] [ Html.text token.text ]


kindClass : Kind -> String
kindClass kind =
    case kind of
        Keyword ->
            "tk-keyword"

        TypeName ->
            "tk-type"

        ProofWord ->
            "tk-proof"

        Definition ->
            "tk-definition"

        Name ->
            "tk-name"

        Member ->
            "tk-name"

        Number ->
            "tk-number"

        Literal ->
            "tk-literal"

        Comment ->
            "tk-comment"

        Operator ->
            "tk-operator"

        Symbol ->
            "tk-symbol"

        Space ->
            ""


{-| A textarea laid exactly over its own highlighted copy. The textarea holds
the caret and the text; the copy underneath supplies the colour.

Tab and Enter are typed by the few lines of JavaScript next to this app, not
here: what they insert has to be in the textarea before the next key arrives,
and Elm only redraws once a frame. The textarea reports the result through
`onEdit`, like any other typing.

-}
editor :
    { id : String
    , value : String
    , onEdit : String -> msg
    , onRun : msg
    , onLeave : msg
    }
    -> Html msg
editor config =
    Html.div [ Attr.class "editor" ]
        [ Html.div [ Attr.class "editor-sheet" ]
            [ Html.pre [ Attr.class "code editor-colour", Attr.attribute "aria-hidden" "true" ]
                [ Html.code [] (spans config.value ++ [ Html.text " " ]) ]
            , Html.textarea
                [ Attr.id config.id
                , Attr.class "editor-input"
                , Attr.value config.value
                , Attr.spellcheck False
                , Attr.attribute "autocapitalize" "off"
                , Attr.attribute "autocomplete" "off"
                , Attr.attribute "autocorrect" "off"
                , Attr.attribute "aria-label" "Elm source. Tab indents. Escape moves on to the Run button."
                , Events.onInput config.onEdit
                , Events.preventDefaultOn "keydown" (keys config)
                ]
                []
            ]
        ]


keys : { a | onRun : msg, onLeave : msg } -> Decoder ( msg, Bool )
keys config =
    Decode.map2 Tuple.pair
        (Decode.field "key" Decode.string)
        (Decode.map2 (||) (Decode.field "metaKey" Decode.bool) (Decode.field "ctrlKey" Decode.bool))
        |> Decode.andThen
            (\stroke ->
                case stroke of
                    ( "Enter", True ) ->
                        Decode.succeed ( config.onRun, True )

                    ( "Escape", _ ) ->
                        Decode.succeed ( config.onLeave, False )

                    _ ->
                        Decode.fail "not a key the editor handles"
            )
