module Course.Inline exposing (Inline(..), balanced, parse, plain)

{-| Lesson prose is plain text with three marks: `code`, **strong** and
_emphasis_. Marks do not nest, and a mark never spans a line of thought.
-}


type Inline
    = Text String
    | Code String
    | Strong String
    | Emphasis String


parse : String -> List Inline
parse source =
    source
        |> String.split "`"
        |> List.indexedMap
            (\index piece ->
                if isOdd index then
                    [ Code piece ]

                else
                    strongs piece
            )
        |> List.concat
        |> List.filter (isEmpty >> not)


strongs : String -> List Inline
strongs source =
    source
        |> String.split "**"
        |> List.indexedMap
            (\index piece ->
                if isOdd index then
                    [ Strong piece ]

                else
                    emphases piece
            )
        |> List.concat


emphases : String -> List Inline
emphases source =
    source
        |> String.split "_"
        |> List.indexedMap
            (\index piece ->
                if isOdd index then
                    Emphasis piece

                else
                    Text piece
            )


isOdd : Int -> Bool
isOdd index =
    modBy 2 index == 1


isEmpty : Inline -> Bool
isEmpty inline =
    case inline of
        Text piece ->
            String.isEmpty piece

        Code piece ->
            String.isEmpty piece

        Strong piece ->
            String.isEmpty piece

        Emphasis piece ->
            String.isEmpty piece


{-| Every opening mark has its closing mark, and has it before the next piece
of code: `parse` reads the text between two pieces of code on its own, so a
strong passage that runs across code would come out with its bold inverted.
-}
balanced : String -> Bool
balanced source =
    let
        outsideCode =
            source
                |> String.split "`"
                |> List.indexedMap Tuple.pair
                |> List.filter (Tuple.first >> isOdd >> not)
                |> List.map Tuple.second

        closes mark =
            outsideCode
                |> List.all (\piece -> modBy 2 (List.length (String.split mark piece)) == 1)
    in
    (modBy 2 (List.length (String.split "`" source)) == 1)
        && closes "**"
        && closes "_"


{-| The words of a piece of prose, without its marks.
-}
plain : String -> String
plain source =
    parse source
        |> List.map
            (\inline ->
                case inline of
                    Text piece ->
                        piece

                    Code piece ->
                        piece

                    Strong piece ->
                        piece

                    Emphasis piece ->
                        piece
            )
        |> String.concat
