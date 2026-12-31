module Course.View.Figure exposing (drawing, laidOut, view)

{-| Draws a `Figure`: the canvas, and for a figure with several frames the
controls that step through them.

Shapes are keyed. One that is the same in two frames stays on the page
untouched, one with a `key` glides to its new place, and one that was not in
the frame the reader came from fades in.

-}

import Course.Figure as Figure exposing (Anchor(..), Face(..), Figure, Frame, Heads(..), Look(..), Mark(..), Shape(..), Size(..), Step, Style, Tone(..))
import Course.View.Code as Code
import Dict
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events
import Set exposing (Set)
import Svg exposing (Svg)
import Svg.Attributes as SvgAttr
import Svg.Keyed


{-| One figure in a lesson. `step` is where the reader has stepped to and
from, or `Nothing` while they have not touched the figure, and `onStep` asks
for another frame.
-}
view : (Int -> msg) -> Maybe Step -> Figure -> Html msg
view onStep step figure =
    let
        count =
            List.length figure.frames

        frameAt index =
            figure.frames
                |> List.drop (clamp 0 (count - 1) index)
                |> List.head
                |> Maybe.withDefault { note = "", shapes = [] }

        shown =
            clamp 0 (count - 1) (step |> Maybe.map .at |> Maybe.withDefault 0)

        frame =
            frameAt shown

        -- what the reader has in front of them already: the frame they came from
        known =
            step
                |> Maybe.map (\{ from } -> frameAt from |> .shapes |> named |> List.map Tuple.first |> Set.fromList)
    in
    Html.figure
        [ Attr.classList [ ( "fig", True ), ( "fig-stepped", count > 1 ) ]
        , Attr.attribute "data-figure" figure.id
        ]
        ([ Html.p [ Attr.class "fig-swipe" ]
            [ Html.text "This picture is wider than the screen. Swipe it sideways to see the rest." ]
         , stage figure known frame
         ]
            ++ (if count > 1 then
                    [ Html.div [ Attr.class "fig-steps" ]
                        [ Html.p [ Attr.class "fig-note", Attr.attribute "aria-live" "polite" ]
                            (Html.span [ Attr.class "fig-count" ]
                                [ Html.text (String.fromInt (shown + 1) ++ " of " ++ String.fromInt count) ]
                                :: Code.prose frame.note
                            )
                        , Html.div [ Attr.class "fig-buttons" ]
                            [ Html.button
                                [ Attr.class "button button-small"
                                , Attr.disabled (shown == 0)
                                , Events.onClick (onStep (shown - 1))
                                ]
                                [ Html.text "Back" ]
                            , if shown == count - 1 then
                                Html.button
                                    [ Attr.class "button button-small", Events.onClick (onStep 0) ]
                                    [ Html.text "Start again" ]

                              else
                                Html.button
                                    [ Attr.class "button button-small button-primary fig-next", Events.onClick (onStep (shown + 1)) ]
                                    [ Html.text "Next step" ]
                            ]
                        ]
                    ]

                else
                    []
               )
            ++ [ Html.figcaption [] (Code.prose figure.caption) ]
        )


{-| Every frame of a figure, one under the other, for looking a whole figure
over at once.
-}
laidOut : Figure -> Html msg
laidOut figure =
    Html.figure [ Attr.class "fig fig-laid-out", Attr.attribute "data-figure" figure.id ]
        (List.concatMap
            (\frame ->
                [ stage figure Nothing frame
                , if String.isEmpty frame.note then
                    Html.text ""

                  else
                    Html.p [ Attr.class "fig-note" ] (Code.prose frame.note)
                ]
            )
            figure.frames
            ++ [ Html.figcaption [] (Code.prose figure.caption) ]
        )


{-| Shapes on a canvas of their own size, with nothing around them: for a
drawing that is not a lesson's figure.
-}
drawing : Float -> Float -> String -> List Shape -> Html msg
drawing wide high alt shapes =
    Svg.svg
        [ SvgAttr.viewBox ("0 0 " ++ number wide ++ " " ++ number high)
        , SvgAttr.class "fig-canvas"
        , Attr.attribute "role" "img"
        , Attr.attribute "aria-label" alt
        ]
        [ Svg.Keyed.node "g" [] (keyed Nothing shapes) ]


{-| The canvas. Its dots sit on the same grid the shapes are placed on, one
every 20 units. `known` holds the names of the shapes the reader has seen in
the frame they came from, if they came from one.
-}
stage : Figure -> Maybe (Set String) -> Frame -> Html msg
stage figure known frame =
    Html.div [ Attr.class "fig-stage" ]
        [ Svg.svg
            [ SvgAttr.viewBox ("0 0 " ++ number Figure.width ++ " " ++ number figure.height)
            , SvgAttr.class "fig-canvas"
            , Attr.attribute "role" "img"
            , Attr.attribute "aria-label" figure.alt
            ]
            [ dots figure.height
            , Svg.Keyed.node "g" [] (keyed known frame.shapes)
            ]
        ]


{-| The dot grid, as one line per row that is dashed down to dots. A pattern
would need a name, and a page with several figures would hold that name
several times.
-}
dots : Float -> Svg msg
dots height =
    Svg.path
        [ SvgAttr.class "fig-dots"
        , List.range 0 (ceiling (height / 20) - 1)
            |> List.map (\row -> "M10 " ++ String.fromInt (row * 20 + 10) ++ "H" ++ number Figure.width)
            |> String.join ""
            |> SvgAttr.d
        ]
        []


{-| The shapes of a frame, drawn, each under the name it keeps from frame to
frame. A shape whose name is not among the `known` ones is new to the reader.
-}
keyed : Maybe (Set String) -> List Shape -> List ( String, Svg msg )
keyed known shapes =
    named shapes
        |> List.map
            (\( name, shape ) ->
                ( name
                , place
                    (known
                        |> Maybe.map (\names -> not (Set.member name names))
                        |> Maybe.withDefault False
                    )
                    shape
                )
            )


{-| A name for each shape of a frame: its signature, numbered where several
shapes of the frame share one.
-}
named : List Shape -> List ( String, Shape )
named shapes =
    shapes
        |> List.foldl
            (\shape ( seen, drawn ) ->
                let
                    name =
                        Figure.signature shape

                    earlier =
                        Dict.get name seen |> Maybe.withDefault 0
                in
                ( Dict.insert name (earlier + 1) seen
                , ( if earlier == 0 then
                        name

                    else
                        name ++ " #" ++ String.fromInt earlier
                  , shape
                  )
                    :: drawn
                )
            )
            ( Dict.empty, [] )
        |> Tuple.second
        |> List.reverse


place : Bool -> Shape -> Svg msg
place new shape =
    let
        class name =
            SvgAttr.class
                (if new then
                    name ++ " fig-new"

                 else
                    name
                )
    in
    case shape of
        Keyed _ inner ->
            let
                ( x, y ) =
                    Figure.origin inner
            in
            Svg.g
                [ class "fig-shape fig-glide"
                , Attr.style "transform" ("translate(" ++ number x ++ "px," ++ number y ++ "px)")
                ]
                [ paint (Figure.shift -x -y inner) ]

        _ ->
            Svg.g [ class "fig-shape" ] [ paint shape ]


paint : Shape -> Svg msg
paint shape =
    case shape of
        Tile x y w h style label ->
            let
                corner =
                    number
                        (if style.pill then
                            h / 2

                         else
                            min 9 (h / 2)
                        )
            in
            Svg.g [ SvgAttr.class (classes "fig-tile" style) ]
                (Svg.rect
                    [ SvgAttr.class "fig-box"
                    , SvgAttr.x (number x)
                    , SvgAttr.y (number y)
                    , SvgAttr.width (number w)
                    , SvgAttr.height (number h)
                    , SvgAttr.rx corner
                    ]
                    []
                    :: writing (x + w / 2) (y + h / 2) style label
                )

        Words x y style text ->
            Svg.g [ SvgAttr.class (classes "fig-words" style) ] (writing x y style text)

        Arrow from to style label ->
            Svg.g [ SvgAttr.class (classes "fig-arrow" style) ] (arrowParts from to style label)

        Line points style ->
            Svg.polyline
                [ SvgAttr.class (classes "fig-line" style)
                , SvgAttr.points (points |> List.map (\( x, y ) -> number x ++ "," ++ number y) |> String.join " ")
                ]
                []

        Disc x y r style label ->
            Svg.g [ SvgAttr.class (classes "fig-tile" style) ]
                (Svg.circle
                    [ SvgAttr.class "fig-box"
                    , SvgAttr.cx (number x)
                    , SvgAttr.cy (number y)
                    , SvgAttr.r (number r)
                    ]
                    []
                    :: writing x y style label
                )

        Badge kind x y style ->
            Svg.g
                [ SvgAttr.class ("fig-mark mark-" ++ markClass kind)
                , SvgAttr.transform ("translate(" ++ number x ++ " " ++ number y ++ ") scale(" ++ number (markScale style.size) ++ ")")
                ]
                (Svg.circle [ SvgAttr.r "11", SvgAttr.class "fig-mark-disc" ] [] :: markGlyph kind)

        Path d style ->
            Svg.path [ SvgAttr.class (classes "fig-path" style), SvgAttr.d d ] []

        Group shapes ->
            Svg.g [] (List.map paint shapes)

        Moved dx dy inner ->
            Svg.g [ SvgAttr.transform ("translate(" ++ number dx ++ " " ++ number dy ++ ")") ] [ paint inner ]

        Keyed _ inner ->
            paint inner


classes : String -> Style -> String
classes base style =
    [ ( base, True )
    , ( "tone-" ++ toneClass style.tone, True )
    , ( "look-" ++ lookClass style.look, True )
    , ( "face-" ++ faceClass style.face, True )
    , ( "size-" ++ sizeClass style.size, True )
    , ( "is-bold", style.bold )
    , ( "is-dashed", style.dashed )
    ]
        |> List.filter Tuple.second
        |> List.map Tuple.first
        |> String.join " "


{-| Text centred on a line through `y`. A label with line breaks is centred
as a block.
-}
writing : Float -> Float -> Style -> String -> List (Svg msg)
writing x y style text =
    if String.isEmpty text then
        []

    else
        let
            rows =
                String.lines text

            leading =
                lineHeight style.size

            top =
                y - toFloat (List.length rows - 1) * leading / 2
        in
        rows
            |> List.indexedMap
                (\index row ->
                    Svg.text_
                        [ SvgAttr.class "fig-text"
                        , SvgAttr.x (number x)
                        , SvgAttr.y (number (top + toFloat index * leading))
                        , SvgAttr.textAnchor (anchorName style.anchor)
                        , SvgAttr.dominantBaseline "central"
                        ]
                        [ Svg.text row ]
                )


lineHeight : Size -> Float
lineHeight size =
    case size of
        Small ->
            15

        Normal ->
            18

        Large ->
            23

        Huge ->
            34


anchorName : Anchor -> String
anchorName anchor =
    case anchor of
        Start ->
            "start"

        Middle ->
            "middle"

        End ->
            "end"



-- ARROWS


arrowParts : ( Float, Float ) -> ( Float, Float ) -> Style -> String -> List (Svg msg)
arrowParts ( fx, fy ) ( tx, ty ) style label =
    let
        length =
            sqrt ((tx - fx) ^ 2 + (ty - fy) ^ 2)
                |> max 1

        -- to the left of the direction of travel
        ( nx, ny ) =
            ( (ty - fy) / length, -(tx - fx) / length )

        ( cx, cy ) =
            ( (fx + tx) / 2 + nx * style.bend * 2, (fy + ty) / 2 + ny * style.bend * 2 )

        headLength =
            11

        tip ( px, py ) =
            -- the unit vector from the control point to an end, and the point
            -- where the shaft stops short of that end
            let
                reach =
                    sqrt ((px - cx) ^ 2 + (py - cy) ^ 2)
                        |> max 1

                ( ux, uy ) =
                    ( (px - cx) / reach, (py - cy) / reach )
            in
            { unit = ( ux, uy ), stop = ( px - ux * (headLength - 2), py - uy * (headLength - 2) ) }

        ( front, back ) =
            ( tip ( tx, ty ), tip ( fx, fy ) )

        ( sx, sy ) =
            case style.heads of
                Both ->
                    back.stop

                Forward ->
                    ( fx, fy )

        ( ex, ey ) =
            front.stop

        shaft =
            "M"
                ++ number sx
                ++ " "
                ++ number sy
                ++ " Q"
                ++ number cx
                ++ " "
                ++ number cy
                ++ " "
                ++ number ex
                ++ " "
                ++ number ey

        head ( px, py ) ( ux, uy ) =
            let
                ( bx, by ) =
                    ( px - ux * headLength, py - uy * headLength )
            in
            Svg.path
                [ SvgAttr.class "fig-head"
                , SvgAttr.d
                    ("M"
                        ++ number px
                        ++ " "
                        ++ number py
                        ++ " L"
                        ++ number (bx - uy * 5.5)
                        ++ " "
                        ++ number (by + ux * 5.5)
                        ++ " L"
                        ++ number (bx + uy * 5.5)
                        ++ " "
                        ++ number (by - ux * 5.5)
                        ++ " Z"
                    )
                ]
                []

        -- the middle of the curve, and the side of it the label goes on
        ( mx, my ) =
            ( (fx + 2 * cx + tx) / 4, (fy + 2 * cy + ty) / 4 )

        side =
            if style.bend < 0 then
                -1

            else
                1

        -- beside a steep arrow, and above or below a flat one: on the outside
        -- of its curve, where the text cannot run into the line
        ( lx, ly, anchor ) =
            if abs nx > 0.3 then
                ( mx + nx * side * 10
                , my + ny * side * 10
                , if nx * side > 0 then
                    Start

                  else
                    End
                )

            else
                ( mx, my + ny * side * 14, Middle )
    in
    [ Svg.path [ SvgAttr.class "fig-shaft", SvgAttr.d shaft ] []
    , head ( tx, ty ) front.unit
    ]
        ++ (case style.heads of
                Both ->
                    [ head ( fx, fy ) back.unit ]

                Forward ->
                    []
           )
        ++ (if String.isEmpty label then
                []

            else
                [ Svg.text_
                    [ SvgAttr.class "fig-text fig-arrow-label"
                    , SvgAttr.x (number lx)
                    , SvgAttr.y (number ly)
                    , SvgAttr.textAnchor (anchorName anchor)
                    , SvgAttr.dominantBaseline "central"
                    ]
                    [ Svg.text label ]
                ]
           )



-- MARKS


markScale : Size -> Float
markScale size =
    case size of
        Small ->
            0.75

        Normal ->
            1

        Large ->
            1.5

        Huge ->
            2.2


markClass : Mark -> String
markClass kind =
    case kind of
        Check ->
            "check"

        Cross ->
            "cross"

        Lock ->
            "lock"

        Query ->
            "query"

        Bang ->
            "bang"

        Dots ->
            "dots"


markGlyph : Mark -> List (Svg msg)
markGlyph kind =
    case kind of
        Check ->
            [ Svg.path [ SvgAttr.class "fig-mark-stroke", SvgAttr.d "M-5 0.6l3.3 3.5L5.4 -4" ] [] ]

        Cross ->
            [ Svg.path [ SvgAttr.class "fig-mark-stroke", SvgAttr.d "M-4 -4L4 4M4 -4L-4 4" ] [] ]

        Lock ->
            [ Svg.path [ SvgAttr.class "fig-mark-stroke", SvgAttr.d "M-2.7 -1V-3a2.7 2.7 0 015.4 0V-1" ] []
            , Svg.rect [ SvgAttr.class "fig-mark-fill", SvgAttr.x "-4.4", SvgAttr.y "-1.2", SvgAttr.width "8.8", SvgAttr.height "6.8", SvgAttr.rx "1.4" ] []
            ]

        Query ->
            [ Svg.path [ SvgAttr.class "fig-mark-stroke", SvgAttr.d "M-3 -2.6a3 3 0 115 2.2c-1.1 0.9 -2 1.4 -2 2.9" ] []
            , Svg.circle [ SvgAttr.class "fig-mark-fill", SvgAttr.cx "0", SvgAttr.cy "5.6", SvgAttr.r "1.4" ] []
            ]

        Bang ->
            [ Svg.path [ SvgAttr.class "fig-mark-stroke", SvgAttr.d "M0 -5.6V1.6" ] []
            , Svg.circle [ SvgAttr.class "fig-mark-fill", SvgAttr.cx "0", SvgAttr.cy "5.4", SvgAttr.r "1.4" ] []
            ]

        Dots ->
            [ Svg.circle [ SvgAttr.class "fig-mark-fill", SvgAttr.cx "-5", SvgAttr.cy "0", SvgAttr.r "1.6" ] []
            , Svg.circle [ SvgAttr.class "fig-mark-fill", SvgAttr.cx "0", SvgAttr.cy "0", SvgAttr.r "1.6" ] []
            , Svg.circle [ SvgAttr.class "fig-mark-fill", SvgAttr.cx "5", SvgAttr.cy "0", SvgAttr.r "1.6" ] []
            ]



-- NAMES FOR THE STYLESHEET


toneClass : Tone -> String
toneClass value =
    case value of
        Blue ->
            "blue"

        Green ->
            "green"

        Orange ->
            "orange"

        Purple ->
            "purple"

        Ink ->
            "ink"

        Grey ->
            "grey"

        Red ->
            "red"

        Yellow ->
            "yellow"


lookClass : Look -> String
lookClass value =
    case value of
        Solid ->
            "solid"

        Soft ->
            "soft"

        Outline ->
            "outline"

        Ghost ->
            "ghost"


faceClass : Face -> String
faceClass value =
    case value of
        Sans ->
            "sans"

        Mono ->
            "mono"

        Hand ->
            "hand"

        Math ->
            "math"


sizeClass : Size -> String
sizeClass value =
    case value of
        Small ->
            "small"

        Normal ->
            "normal"

        Large ->
            "large"

        Huge ->
            "huge"


number : Float -> String
number value =
    (toFloat (round (value * 10)) / 10)
        |> String.fromFloat
