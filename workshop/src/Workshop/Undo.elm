module Workshop.Undo exposing (Document, Trial, code, definition, expected, history, original, run, undo, value)

{-| Keep the editor simulation and the lesson examples on the same Elm
functions. Stack is imported directly from examples/stack/src.
-}

import Stack exposing (Stack(..))


type alias Document =
    { title : String, history : List String }


type alias Trial =
    { before : Document
    , once : Document
    , after : Document
    , wanted : Document
    , twice : Bool
    , titleOnly : Bool
    , passes : Bool
    }


toList : Stack a -> List a
toList stack =
    case stack of
        Empty ->
            []

        Push x rest ->
            x :: toList rest


original : Document -> Document
original doc =
    case doc.history |> List.foldr Stack.push Stack.empty |> Stack.pop of
        Nothing ->
            doc

        Just ( title, rest ) ->
            { title = title, history = toList rest }


{-| The intentionally broken version the reader gets to inspect.
-}
undo : Document -> Document
undo doc =
    case doc.history of
        [] ->
            doc

        previous :: _ ->
            { title = previous, history = [] }


definition : String
definition =
    """undo doc =
    case doc.history of
        [] ->
            doc

        previous :: _ ->
            { title = previous, history = [] }"""


expected : Int -> Document
expected count =
    { title = "Final", history = List.take count [ "Draft", "Idea", "Notes" ] }


run : Int -> Int -> Trial
run number choice =
    let
        twice =
            number == 1 && choice == 1

        titleOnly =
            number == 1 || (number == 2 && choice == 0)

        before =
            expected
                (if number == 3 || number == 6 then
                    choice + 1

                 else
                    2
                )

        once =
            undo before

        after =
            if twice then
                undo once

            else
                once

        wanted =
            if twice then
                { title = "Idea", history = [] }

            else
                { title = "Draft", history = List.drop 1 before.history }

        passes =
            if titleOnly then
                after.title == wanted.title

            else
                after == wanted
    in
    Trial before once after wanted twice titleOnly passes


quote : String -> String
quote s =
    "\"" ++ s ++ "\""


history : List String -> String
history titles =
    if List.isEmpty titles then
        "[]"

    else
        "[ " ++ String.join ", " (List.map quote titles) ++ " ]"


value : Bool -> Document -> String
value titleOnly d =
    if titleOnly then
        quote d.title

    else
        "{ title = " ++ quote d.title ++ ", history = " ++ history d.history ++ " }"


document : Int -> Document -> String
document columns d =
    let
        pad =
            "\n" ++ String.repeat columns " "

        line =
            if List.length d.history > 1 then
                "\n"
                    ++ String.repeat
                        (if columns == 4 then
                            8

                         else
                            16
                        )
                        " "

            else
                " "
    in
    "{ title = " ++ quote d.title ++ pad ++ ", history =" ++ line ++ history d.history ++ pad ++ "}"


code : Trial -> String
code t =
    let
        call =
            if t.twice then
                "before |> undo |> undo"

            else
                "undo before"

        comparison =
            if t.titleOnly then
                "after.title == " ++ quote t.wanted.title

            else
                "after\n        == " ++ document 11 t.wanted
    in
    "before =\n    " ++ document 4 t.before ++ "\n\n\nafter =\n    " ++ call ++ "\n\n\npasses =\n    " ++ comparison
