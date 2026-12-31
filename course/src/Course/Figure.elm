module Course.Figure exposing
    ( Figure, Frame, still, steps
    , Shape(..), tile, chip, chipFrom, chipWidth, words, code, note, sym, arrow, line, disc, mark, Mark(..), path, marker, highlight, group
    , stack, someStack, under, over, paper, seal, cloud
    , Style, Tone(..), Look(..), Face(..), Size(..), Anchor(..), Heads(..)
    , tone, look, solid, soft, outline, ghost, mono, hand, math, small, large, huge, bold, regular
    , middle, end, dashed, bend, bothWays, labelled, pill, key
    , width, shift, origin, signature, spoken, written
    , Step
    )

{-| The pictures in the lessons.

A figure is data: a list of shapes on a canvas 720 units wide. Because it is
data, the page can draw every figure in one style, move a shape from one frame
to the next, and the build can read every word in a picture and hold it to the
same vocabulary rule as the prose around it.


# House rules for drawing one

  - One idea per figure, and it is the idea of the lesson. If the lesson would
    read the same without the picture, draw a different picture.
  - Draw the thing itself: a stack is blocks standing on a plate, an input is
    a block or a token, a proof step is an arrow from one line to the next.
    A box with a word in it is a last resort.
  - Colour means something. A lesson's own branch colour is the default:
    `Blue` State it, `Green` Prove it, `Orange` Fine print, `Purple` Trust it.
    `Green` also means holds or proved, `Red` fails, `Grey` not looked at,
    `Yellow` (only through `marker`) says look here.
  - Words in a picture are labels, not sentences. Code goes in `mono` (`chip`
    and `code` do that for you), and everything said in a picture obeys the
    vocabulary rule: no term the lesson and the skills below it have not
    taught. A label is plain text: the marks of a paragraph do not work in it.
  - The canvas is 720 wide, with a dot every 20 units. Leave 20 clear at
    every edge, and make the canvas only as tall as the drawing needs.
  - Sizes, for laying things out: a character of code is 8.4 wide (7.2 small,
    10.8 large, 16.8 huge), a character of other text about 7.5 (6.5 small,
    10 large). A line of text is 18 high.
  - A process is a `steps` figure: one frame per step, each with a note of one
    short sentence. Give a shape that moves between frames the same `key` in
    both, and it glides. A shape that is the same in two frames stays put.


# Figures

@docs Figure, Frame, still, steps


# Shapes

@docs Shape, tile, chip, chipFrom, chipWidth, words, code, note, sym, arrow, line, disc, mark, Mark, path, marker, highlight, group


# Things drawn from shapes

@docs stack, someStack, under, over, paper, seal, cloud


# How a shape looks

@docs Style, Tone, Look, Face, Size, Anchor, Heads
@docs tone, look, solid, soft, outline, ghost, mono, hand, math, small, large, huge, bold, regular
@docs middle, end, dashed, bend, bothWays, labelled, pill, key


# For the page and the build

@docs width, shift, origin, signature, spoken, written

-}


{-| `id` names the figure on the page and has to be unique in the course.
`alt` says what the picture shows, for someone who cannot see it. `caption`
is prose, with the same three marks as a paragraph.
-}
type alias Figure =
    { id : String
    , alt : String
    , caption : String
    , height : Float
    , frames : List Frame
    }


type alias Frame =
    { note : String
    , shapes : List Shape
    }


{-| A reader's place in a figure with several frames: the frame they are
looking at, and the frame they stepped there from. A shape that is in the
first and not in the second is new to them.
-}
type alias Step =
    { at : Int
    , from : Int
    }


{-| Every figure is this wide. The height is the figure's own.
-}
width : Float
width =
    720


{-| A picture that does not change.
-}
still : String -> Float -> { alt : String, caption : String } -> List Shape -> Figure
still id height about shapes =
    { id = id
    , alt = about.alt
    , caption = about.caption
    , height = height
    , frames = [ { note = "", shapes = shapes } ]
    }


{-| A picture the reader steps through. Each frame is a note and what is on
the canvas at that step.
-}
steps : String -> Float -> { alt : String, caption : String } -> List ( String, List Shape ) -> Figure
steps id height about frames =
    { id = id
    , alt = about.alt
    , caption = about.caption
    , height = height
    , frames = List.map (\( said, shapes ) -> { note = said, shapes = shapes }) frames
    }



-- SHAPES


type Shape
    = Tile Float Float Float Float Style String
    | Words Float Float Style String
    | Arrow ( Float, Float ) ( Float, Float ) Style String
    | Line (List ( Float, Float )) Style
    | Disc Float Float Float Style String
    | Badge Mark Float Float Style
    | Path String Style
    | Group (List Shape)
    | Moved Float Float Shape
    | Keyed String Shape


type alias Style =
    { tone : Tone
    , look : Look
    , face : Face
    , size : Size
    , bold : Bool
    , anchor : Anchor
    , dashed : Bool
    , bend : Float
    , heads : Heads
    , pill : Bool
    }


type Tone
    = Blue
    | Green
    | Orange
    | Purple
    | Ink
    | Grey
    | Red
    | Yellow


{-| `Solid` is filled with the colour, `Soft` with a tint of it, `Outline`
only draws the edge, and `Ghost` is a dashed edge: something not there yet,
or not known.
-}
type Look
    = Solid
    | Soft
    | Outline
    | Ghost


{-| `Sans` for labels, `Mono` for code, `Hand` for a remark written next to
the drawing, `Math` for a symbol.
-}
type Face
    = Sans
    | Mono
    | Hand
    | Math


type Size
    = Small
    | Normal
    | Large
    | Huge


type Anchor
    = Start
    | Middle
    | End


type Heads
    = Forward
    | Both


{-| Small round signs: holds, fails, shut, not known, look out, and more of
the same.
-}
type Mark
    = Check
    | Cross
    | Lock
    | Query
    | Bang
    | Dots


plain : Style
plain =
    { tone = Ink
    , look = Soft
    , face = Sans
    , size = Normal
    , bold = False
    , anchor = Start
    , dashed = False
    , bend = 0
    , heads = Forward
    , pill = False
    }


{-| A block with a label in the middle: `tile x y width height label`, where
`x y` is its top left corner. A label may hold a line break.
-}
tile : Float -> Float -> Float -> Float -> String -> Shape
tile x y w h label =
    Tile x y w h { plain | bold = True, anchor = Middle } label


{-| A piece of code on a small plate, centred on `x y` and as wide as the code
needs.
-}
chip : Float -> Float -> String -> Shape
chip x y source =
    let
        w =
            chipWidth source
    in
    Tile (x - w / 2) (y - 14) w 28 { plain | face = Mono, anchor = Middle } source


{-| The same plate, placed by its left end: `chipFrom left y source`. Use it
to set plates in a row, each starting `chipWidth` after the one before.
-}
chipFrom : Float -> Float -> String -> Shape
chipFrom left y source =
    chip (left + chipWidth source / 2) y source


{-| How wide `chip` draws a piece of code.
-}
chipWidth : String -> Float
chipWidth source =
    toFloat (String.length source) * 8.4 + 20


{-| A line of text. `x y` is where it starts, and `y` is the middle of the
line, so text and a block at the same `y` line up. `middle` and `end` change
which point of the text sits on `x`.
-}
words : Float -> Float -> String -> Shape
words x y text =
    Words x y plain text


{-| A line of code with no plate under it.
-}
code : Float -> Float -> String -> Shape
code x y source =
    Words x y { plain | face = Mono } source


{-| A remark in the teacher's hand, for pointing something out.
-}
note : Float -> Float -> String -> Shape
note x y text =
    Words x y { plain | face = Hand, bold = True } text


{-| A symbol, drawn large and centred on `x y`.
-}
sym : Float -> Float -> String -> Shape
sym x y text =
    Words x y { plain | face = Math, size = Huge, anchor = Middle } text


{-| An arrow from one point to another. `bend` curves it, `dashed` dashes it,
`labelled` writes along it.
-}
arrow : ( Float, Float ) -> ( Float, Float ) -> Shape
arrow from to =
    Arrow from to { plain | look = Outline } ""


{-| A line through the points, with no head.
-}
line : List ( Float, Float ) -> Shape
line points =
    Line points { plain | look = Outline }


{-| A round token centred on `x y`, with an optional label.
-}
disc : Float -> Float -> Float -> String -> Shape
disc x y r label =
    Disc x y r { plain | bold = True, anchor = Middle } label


{-| One of the small round signs, centred on `x y`.
-}
mark : Mark -> Float -> Float -> Shape
mark kind x y =
    Badge kind x y plain


{-| Anything else: an SVG path in canvas units. It carries no words, so keep
it for outlines the other shapes cannot make.
-}
path : String -> Shape
path d =
    Path d { plain | look = Outline }


{-| A stroke of highlighter over whatever was drawn before it. The drawing
shows through.
-}
marker : Float -> Float -> Float -> Float -> Shape
marker x y w h =
    Tile x y w h { plain | tone = Yellow, look = Solid } ""


{-| Highlighter over one part of a piece of code: `highlight left y source
part` marks the first `part` in the `source` of a plate set with
`chipFrom left y source`. For a line set with `code x y source`, give
`x - 10` as `left`.
-}
highlight : Float -> Float -> String -> String -> Shape
highlight left y source part =
    case String.indexes part source of
        index :: _ ->
            marker (left + 7 + toFloat index * 8.4) (y - 11) (toFloat (String.length part) * 8.4 + 6) 22

        [] ->
            Group []


group : List Shape -> Shape
group =
    Group



-- THINGS DRAWN FROM SHAPES


{-| A stack as blocks. `items` reads like the Elm value, top first:
`stack { x = 60, base = 220, width = 120 } [ ( "Push 3", Green ), ( "Push 2", Green ) ]`
draws `Push 3` on `Push 2` on the plate that is `Empty`. `base` is the top
edge of the plate. Each block is 34 high with a gap of 4, so the top of a
stack of n blocks is at `base - n * 38`.
-}
stack : { x : Float, base : Float, width : Float } -> List ( String, Tone ) -> Shape
stack place items =
    let
        count =
            List.length items
    in
    Group
        (plate place
            :: List.indexedMap
                (\index ( label, colour ) ->
                    tile place.x (place.base - toFloat (count - index) * 38) place.width 34 label
                        |> mono
                        |> tone colour
                        |> solid
                )
                items
        )


plate : { x : Float, base : Float, width : Float } -> Shape
plate place =
    Group
        [ Tile (place.x - 10) place.base (place.width + 20) 22 { plain | tone = Grey, face = Mono, size = Small, anchor = Middle } "Empty" ]


{-| A stack nobody has looked inside: a dashed column of any height, named
like the variable that holds it. `height` is how tall to draw it.
-}
someStack : { x : Float, base : Float, width : Float, height : Float } -> String -> Shape
someStack place name =
    let
        top =
            place.base - place.height

        right =
            place.x + place.width

        tooth =
            place.width / 6

        zigzag =
            List.range 0 6
                |> List.map
                    (\index ->
                        number (right - toFloat index * tooth)
                            ++ " "
                            ++ number
                                (if modBy 2 index == 0 then
                                    top

                                 else
                                    top + 9
                                )
                    )
                |> String.join " L"
    in
    Group
        [ Path
            ("M" ++ number place.x ++ " " ++ number place.base ++ " H" ++ number right ++ " V" ++ number top ++ " L" ++ zigzag ++ " Z")
            { plain | tone = Grey, look = Ghost }
        , Words (place.x + place.width / 2) (place.base - place.height / 2 + 4) { plain | face = Mono, size = Large, bold = True, anchor = Middle } name
        ]


{-| A bracket under a stretch of the drawing, with a label below it.
-}
under : Float -> Float -> Float -> String -> Shape
under left right y label =
    Group
        [ Line [ ( left, y - 6 ), ( left, y ), ( right, y ), ( right, y - 6 ) ] { plain | look = Outline }
        , Words ((left + right) / 2) (y + 16) { plain | anchor = Middle, bold = True } label
        ]


{-| A bracket over a stretch of the drawing, with a label above it.
-}
over : Float -> Float -> Float -> String -> Shape
over left right y label =
    Group
        [ Line [ ( left, y + 6 ), ( left, y ), ( right, y ), ( right, y + 6 ) ] { plain | look = Outline }
        , Words ((left + right) / 2) (y - 16) { plain | anchor = Middle, bold = True } label
        ]


{-| A sheet of paper with a folded corner. Draw on top of it.
-}
paper : Float -> Float -> Float -> Float -> Shape
paper x y w h =
    let
        fold =
            18
    in
    Group
        [ Path
            ("M" ++ number x ++ " " ++ number y ++ " H" ++ number (x + w - fold) ++ " L" ++ number (x + w) ++ " " ++ number (y + fold) ++ " V" ++ number (y + h) ++ " H" ++ number x ++ " Z")
            { plain | look = Soft, tone = Grey }
        , Path
            ("M" ++ number (x + w - fold) ++ " " ++ number y ++ " V" ++ number (y + fold) ++ " H" ++ number (x + w))
            { plain | look = Outline, tone = Grey }
        ]


{-| A stamp: a round seal with a scalloped edge, centred on `x y`.
-}
seal : Float -> Float -> Float -> Shape
seal x y r =
    let
        points =
            16

        corner index =
            let
                angle =
                    toFloat index * pi / toFloat points

                reach =
                    if modBy 2 index == 0 then
                        r

                    else
                        r * 0.86
            in
            number (x + reach * cos angle) ++ " " ++ number (y + reach * sin angle)
    in
    Path
        ("M" ++ (List.range 0 (2 * points - 1) |> List.map corner |> String.join " L") ++ " Z")
        { plain | look = Solid, tone = Green }


{-| A soft blob, for a space too big to draw: every stack there is, every
proof that could be tried.
-}
cloud : Float -> Float -> Float -> Float -> Shape
cloud x y w h =
    let
        ( rx, ry ) =
            ( w / 2, h / 2 )

        ( cx, cy ) =
            ( x + rx, y + ry )

        bump index =
            let
                angle =
                    toFloat index * pi / 6

                reach =
                    if modBy 2 index == 0 then
                        1

                    else
                        0.9
            in
            ( cx + rx * reach * cos angle, cy + ry * reach * sin angle )

        curve index =
            let
                ( mx, my ) =
                    bump index

                ( ax, ay ) =
                    bump (index + 1)

                ( qx, qy ) =
                    ( cx + rx * 1.12 * cos ((toFloat index + 0.5) * pi / 6)
                    , cy + ry * 1.12 * sin ((toFloat index + 0.5) * pi / 6)
                    )
            in
            (if index == 0 then
                "M" ++ number mx ++ " " ++ number my ++ " "

             else
                ""
            )
                ++ "Q"
                ++ number qx
                ++ " "
                ++ number qy
                ++ " "
                ++ number ax
                ++ " "
                ++ number ay
    in
    Path
        ((List.range 0 11 |> List.map curve |> String.join " ") ++ " Z")
        { plain | look = Soft, tone = Grey }



-- HOW A SHAPE LOOKS


restyle : (Style -> Style) -> Shape -> Shape
restyle change shape =
    case shape of
        Tile x y w h style label ->
            Tile x y w h (change style) label

        Words x y style text ->
            Words x y (change style) text

        Arrow from to style label ->
            Arrow from to (change style) label

        Line points style ->
            Line points (change style)

        Disc x y r style label ->
            Disc x y r (change style) label

        Badge kind x y style ->
            Badge kind x y (change style)

        Path d style ->
            Path d (change style)

        Group shapes ->
            Group (List.map (restyle change) shapes)

        Moved dx dy inner ->
            Moved dx dy (restyle change inner)

        Keyed name inner ->
            Keyed name (restyle change inner)


tone : Tone -> Shape -> Shape
tone value =
    restyle (\style -> { style | tone = value })


look : Look -> Shape -> Shape
look value =
    restyle (\style -> { style | look = value })


solid : Shape -> Shape
solid =
    look Solid


soft : Shape -> Shape
soft =
    look Soft


outline : Shape -> Shape
outline =
    look Outline


ghost : Shape -> Shape
ghost =
    look Ghost


mono : Shape -> Shape
mono =
    restyle (\style -> { style | face = Mono, bold = False })


hand : Shape -> Shape
hand =
    restyle (\style -> { style | face = Hand, bold = True })


math : Shape -> Shape
math =
    restyle (\style -> { style | face = Math })


small : Shape -> Shape
small =
    restyle (\style -> { style | size = Small })


large : Shape -> Shape
large =
    restyle (\style -> { style | size = Large })


huge : Shape -> Shape
huge =
    restyle (\style -> { style | size = Huge })


bold : Shape -> Shape
bold =
    restyle (\style -> { style | bold = True })


regular : Shape -> Shape
regular =
    restyle (\style -> { style | bold = False })


{-| Centre a line of text on its `x`.
-}
middle : Shape -> Shape
middle =
    restyle (\style -> { style | anchor = Middle })


{-| End a line of text at its `x`.
-}
end : Shape -> Shape
end =
    restyle (\style -> { style | anchor = End })


dashed : Shape -> Shape
dashed =
    restyle (\style -> { style | dashed = True })


{-| Curve an arrow. The number is how far the middle of the arrow is pushed
to its left as it travels, so a negative number curves it the other way.
-}
bend : Float -> Shape -> Shape
bend amount =
    restyle (\style -> { style | bend = amount })


{-| A head at both ends of an arrow.
-}
bothWays : Shape -> Shape
bothWays =
    restyle (\style -> { style | heads = Both })


{-| Write along an arrow.
-}
labelled : String -> Shape -> Shape
labelled text shape =
    case shape of
        Arrow from to style _ ->
            Arrow from to style text

        Keyed name inner ->
            Keyed name (labelled text inner)

        Moved dx dy inner ->
            Moved dx dy (labelled text inner)

        _ ->
            shape


{-| Round the ends of a block all the way.
-}
pill : Shape -> Shape
pill =
    restyle (\style -> { style | pill = True })


{-| Name a shape, so the same shape in the next frame is the same thing on
the page and glides to its new place.
-}
key : String -> Shape -> Shape
key name shape =
    Keyed name shape



-- FOR THE PAGE AND THE BUILD


{-| Move a shape.
-}
shift : Float -> Float -> Shape -> Shape
shift dx dy shape =
    case shape of
        Tile x y w h style label ->
            Tile (x + dx) (y + dy) w h style label

        Words x y style text ->
            Words (x + dx) (y + dy) style text

        Arrow ( fx, fy ) ( tx, ty ) style label ->
            Arrow ( fx + dx, fy + dy ) ( tx + dx, ty + dy ) style label

        Line points style ->
            Line (List.map (\( x, y ) -> ( x + dx, y + dy )) points) style

        Disc x y r style label ->
            Disc (x + dx) (y + dy) r style label

        Badge kind x y style ->
            Badge kind (x + dx) (y + dy) style

        Path _ _ ->
            Moved dx dy shape

        Group shapes ->
            Group (List.map (shift dx dy) shapes)

        Moved x y inner ->
            Moved (x + dx) (y + dy) inner

        Keyed name inner ->
            Keyed name (shift dx dy inner)


{-| The point a shape is placed by. A keyed shape is drawn relative to this
point and moved there, which is what lets it glide.
-}
origin : Shape -> ( Float, Float )
origin shape =
    case shape of
        Tile x y _ _ _ _ ->
            ( x, y )

        Words x y _ _ ->
            ( x, y )

        Disc x y _ _ _ ->
            ( x, y )

        Badge _ x y _ ->
            ( x, y )

        Keyed _ inner ->
            origin inner

        Group (first :: _) ->
            origin first

        Moved dx dy inner ->
            origin inner
                |> Tuple.mapBoth ((+) dx) ((+) dy)

        _ ->
            ( 0, 0 )


{-| A string that is the same for two shapes exactly when they are drawn the
same. The page uses it to leave a shape alone when a step does not change it.
-}
signature : Shape -> String
signature shape =
    case shape of
        Tile x y w h style label ->
            String.join " " [ "tile", number x, number y, number w, number h, styleSignature style, label ]

        Words x y style text ->
            String.join " " [ "words", number x, number y, styleSignature style, text ]

        Arrow ( fx, fy ) ( tx, ty ) style label ->
            String.join " " [ "arrow", number fx, number fy, number tx, number ty, styleSignature style, label ]

        Line points style ->
            String.join " " ("line" :: styleSignature style :: List.map (\( x, y ) -> number x ++ "," ++ number y) points)

        Disc x y r style label ->
            String.join " " [ "disc", number x, number y, number r, styleSignature style, label ]

        Badge kind x y style ->
            String.join " " [ "mark", markName kind, number x, number y, styleSignature style ]

        Path d style ->
            String.join " " [ "path", styleSignature style, d ]

        Group shapes ->
            "group(" ++ String.join ";" (List.map signature shapes) ++ ")"

        Moved dx dy inner ->
            String.join " " [ "moved", number dx, number dy, signature inner ]

        Keyed name _ ->
            "key:" ++ name


styleSignature : Style -> String
styleSignature style =
    String.join ""
        [ toneName style.tone
        , lookName style.look
        , faceName style.face
        , sizeName style.size
        , flag style.bold
        , flag style.dashed
        , flag style.pill
        , number style.bend
        , case style.anchor of
            Start ->
                "s"

            Middle ->
                "m"

            End ->
                "e"
        , case style.heads of
            Forward ->
                "f"

            Both ->
                "b"
        ]


flag : Bool -> String
flag value =
    if value then
        "1"

    else
        "0"


toneName : Tone -> String
toneName value =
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


lookName : Look -> String
lookName value =
    case value of
        Solid ->
            "solid"

        Soft ->
            "soft"

        Outline ->
            "outline"

        Ghost ->
            "ghost"


faceName : Face -> String
faceName value =
    case value of
        Sans ->
            "sans"

        Mono ->
            "mono"

        Hand ->
            "hand"

        Math ->
            "math"


sizeName : Size -> String
sizeName value =
    case value of
        Small ->
            "small"

        Normal ->
            "normal"

        Large ->
            "large"

        Huge ->
            "huge"


markName : Mark -> String
markName kind =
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


{-| Every word a figure says that is not code: its caption, its notes, what
it shows, and its labels.
-}
spoken : Figure -> List String
spoken figure =
    figure.alt
        :: figure.caption
        :: List.concatMap
            (\frame -> frame.note :: List.concatMap (labels (\face -> face /= Mono)) frame.shapes)
            figure.frames
        |> List.filter (String.trim >> String.isEmpty >> not)


{-| Every piece of code a figure shows.
-}
written : Figure -> List String
written figure =
    figure.frames
        |> List.concatMap (\frame -> List.concatMap (labels (\face -> face == Mono)) frame.shapes)
        |> List.filter (String.trim >> String.isEmpty >> not)


labels : (Face -> Bool) -> Shape -> List String
labels wanted shape =
    let
        keep style text =
            if wanted style.face then
                [ text ]

            else
                []
    in
    case shape of
        Tile _ _ _ _ style label ->
            keep style label

        Words _ _ style text ->
            keep style text

        Arrow _ _ style label ->
            keep style label

        Line _ _ ->
            []

        Disc _ _ _ style label ->
            keep style label

        Badge _ _ _ _ ->
            []

        Path _ _ ->
            []

        Group shapes ->
            List.concatMap (labels wanted) shapes

        Moved _ _ inner ->
            labels wanted inner

        Keyed _ inner ->
            labels wanted inner


number : Float -> String
number value =
    (toFloat (round (value * 10)) / 10)
        |> String.fromFloat
