module Course.Layout exposing (Band, Box, Edge, bands, box, edges, height, width)

{-| Where every skill and every prerequisite line is drawn.

Rows are counted from the ground up, so a line always climbs. A line never
passes behind a card: it leaves the top of the lower skill, travels only in
the gaps between rows and the gutters between columns, and enters the bottom
of the skill it supports.

-}

import Course.Skill exposing (Branch(..), SkillId(..))
import Course.Tree as Tree


type alias Box =
    { x : Float
    , y : Float
    , width : Float
    , height : Float
    }


type alias Edge =
    { from : SkillId
    , to : SkillId
    , path : String
    }


columnWidth : Float
columnWidth =
    164


rowHeight : Float
rowHeight =
    88


cardWidth : Float
cardWidth =
    150


cardHeight : Float
cardHeight =
    58


summitWidth : Float
summitWidth =
    500


margin : Float
margin =
    14


topRow : Int
topRow =
    Tree.all
        |> List.map (Tree.meta >> .at >> Tuple.second)
        |> List.maximum
        |> Maybe.withDefault 0


columns : Float
columns =
    Tree.all
        |> List.map (Tree.meta >> .at >> Tuple.first)
        |> List.maximum
        |> Maybe.withDefault 0
        |> (+) 1


width : Float
width =
    2 * margin + columns * columnWidth


{-| Room under the ground row for the name of each branch.
-}
footer : Float
footer =
    38


height : Float
height =
    2 * margin + toFloat topRow * rowHeight + cardHeight + footer


{-| The strip of columns one branch occupies.
-}
type alias Band =
    { branch : Branch
    , box : Box
    }


bands : List Band
bands =
    [ Stating, Proving, Bounding, Trusting ]
        |> List.filterMap
            (\branch ->
                let
                    members =
                        Tree.all
                            |> List.map Tree.meta
                            |> List.filter (\meta -> meta.branch == branch)
                            |> List.map (.at >> Tuple.first)
                in
                Maybe.map2
                    (\first last ->
                        { branch = branch
                        , box =
                            { x = margin + first * columnWidth + 2
                            , y = margin + rowHeight - 9
                            , width = (last - first + 1) * columnWidth - 4
                            , height = height - margin - rowHeight + 5
                            }
                        }
                    )
                    (List.minimum members)
                    (List.maximum members)
            )


box : SkillId -> Box
box id =
    let
        ( column, row ) =
            (Tree.meta id).at

        wide =
            if id == Understand then
                summitWidth

            else
                cardWidth

        centre =
            margin + column * columnWidth + columnWidth / 2
    in
    { x = centre - wide / 2
    , y = margin + toFloat (topRow - row) * rowHeight
    , width = wide
    , height = cardHeight
    }


edges : List Edge
edges =
    Tree.all
        |> List.concatMap
            (\to ->
                (Tree.meta to).needs
                    |> List.map (\from -> { from = from, to = to, path = route from to })
            )


occupied : Int -> Int -> Bool
occupied column row =
    Tree.all
        |> List.any (\id -> (Tree.meta id).at == ( toFloat column, row ))


freeBetween : Int -> Int -> Int -> Bool
freeBetween column low high =
    List.range (low + 1) (high - 1)
        |> List.all (\row -> not (occupied column row))


{-| Lines that share an end are fanned out so they do not pile onto one point.
-}
fan : Float -> SkillId -> List SkillId -> Float
fan spread id siblings =
    let
        ordered =
            siblings
                |> List.sortBy (\sibling -> (box sibling).x)

        index =
            ordered
                |> List.indexedMap Tuple.pair
                |> List.filter (\( _, sibling ) -> sibling == id)
                |> List.head
                |> Maybe.map Tuple.first
                |> Maybe.withDefault 0
    in
    (toFloat index - toFloat (List.length ordered - 1) / 2) * spread


route : SkillId -> SkillId -> String
route from to =
    let
        ( source, target ) =
            ( box from, box to )

        ( ( sourceColumn, sourceRow ), ( targetColumn, targetRow ) ) =
            ( (Tree.meta from).at |> Tuple.mapFirst round
            , (Tree.meta to).at |> Tuple.mapFirst round
            )

        entrySpread =
            if to == Understand then
                72

            else
                16

        sx =
            source.x + source.width / 2 + fan 16 to (Tree.unlocks from)

        tx =
            target.x + target.width / 2 + fan entrySpread from (Tree.meta to).needs

        ( sy, ty ) =
            ( source.y, target.y + target.height )

        gap =
            rowHeight - cardHeight

        lane =
            toFloat (modBy 3 sourceColumn - 1) * 4

        gutter =
            if sourceColumn > targetColumn then
                target.x + target.width + (columnWidth - cardWidth) / 2

            else
                target.x - (columnWidth - cardWidth) / 2
    in
    if targetRow - sourceRow == 1 then
        [ move sx sy, sweep sx sy tx ty lane ]
            |> String.join " "

    else if sourceColumn == targetColumn && freeBetween sourceColumn sourceRow targetRow then
        [ move sx sy, sweep sx sy tx ty 0 ]
            |> String.join " "

    else if freeBetween sourceColumn sourceRow targetRow then
        [ move sx sy, line sx (ty + gap), sweep sx (ty + gap) tx ty lane ]
            |> String.join " "

    else if freeBetween targetColumn sourceRow targetRow then
        [ move sx sy, sweep sx sy tx (sy - gap) lane, line tx ty ]
            |> String.join " "

    else
        [ move sx sy
        , sweep sx sy gutter (sy - gap) lane
        , line gutter (ty + gap)
        , sweep gutter (ty + gap) tx ty lane
        ]
            |> String.join " "


move : Float -> Float -> String
move x y =
    "M" ++ number x ++ " " ++ number y


line : Float -> Float -> String
line x y =
    "L" ++ number x ++ " " ++ number y


{-| An S-shaped curve that leaves and arrives vertically.
-}
sweep : Float -> Float -> Float -> Float -> Float -> String
sweep fromX fromY toX toY lane =
    let
        middle =
            (fromY + toY) / 2 + lane
    in
    [ "C" ++ number fromX, number middle, number toX, number middle, number toX, number toY ]
        |> String.join " "


number : Float -> String
number value =
    (toFloat (round (value * 10)) / 10)
        |> String.fromFloat
