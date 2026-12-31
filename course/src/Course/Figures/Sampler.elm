module Course.Figures.Sampler exposing (pieces, tones)

{-| Every piece of the drawing kit on two canvases, to check the kit by eye.
Shown at the top of the page of every picture, and in no lesson.
-}

import Course.Figure as Figure exposing (Figure, Mark(..), Tone(..))


tones : Figure
tones =
    let
        named =
            [ ( Blue, "Blue" ), ( Green, "Green" ), ( Orange, "Orange" ), ( Purple, "Purple" ), ( Ink, "Ink" ), ( Grey, "Grey" ), ( Red, "Red" ) ]

        looks =
            [ ( Figure.solid, "solid", 46 ), ( Figure.soft, "soft", 96 ), ( Figure.outline, "outline", 146 ), ( Figure.ghost, "ghost", 196 ) ]
    in
    Figure.still "kit-tones"
        290
        { alt = "Blocks in every colour and every look of the kit."
        , caption = "Every tone, in each of the four looks, then as text and as a line."
        }
        (List.concat
            (List.indexedMap
                (\column ( colour, name ) ->
                    let
                        x =
                            88 + toFloat column * 88
                    in
                    List.map (\( look, _, y ) -> Figure.tile x y 78 34 name |> Figure.tone colour |> look) looks
                        ++ [ Figure.words (x + 39) 252 name |> Figure.middle |> Figure.tone colour
                           , Figure.line [ ( x + 4, 270 ), ( x + 74, 270 ) ] |> Figure.tone colour
                           ]
                )
                named
            )
            ++ List.map (\( _, name, y ) -> Figure.words 78 (y + 17) name |> Figure.end |> Figure.small |> Figure.tone Grey) looks
        )


pieces : Figure
pieces =
    Figure.still "kit-pieces"
        470
        { alt = "One of each shape the kit can draw."
        , caption = "One of everything: text, plates, marks, arrows, brackets, and the things built from them."
        }
        [ Figure.words 30 34 "words"
        , Figure.words 100 34 "bold words" |> Figure.bold
        , Figure.code 220 34 "code x y"
        , Figure.note 320 34 "a note in the teacher's hand"
        , Figure.words 560 34 "small" |> Figure.small
        , Figure.words 610 34 "large" |> Figure.large
        , Figure.sym 690 34 "∀"
        , Figure.chip 90 78 "chip 90 78"
        , Figure.chipFrom 160 78 "chipFrom 160 78" |> Figure.tone Blue
        , Figure.highlight 160 78 "chipFrom 160 78" "160"
        , Figure.tile 320 62 110 34 "tile" |> Figure.tone Green |> Figure.solid
        , Figure.tile 444 62 110 34 "pill" |> Figure.tone Orange |> Figure.pill
        , Figure.disc 600 79 17 "d" |> Figure.tone Purple |> Figure.solid
        , Figure.disc 650 79 17 "d" |> Figure.tone Purple
        , Figure.mark Check 50 130
        , Figure.mark Cross 90 130
        , Figure.mark Lock 130 130
        , Figure.mark Query 170 130
        , Figure.mark Bang 210 130
        , Figure.mark Dots 250 130
        , Figure.mark Check 300 130 |> Figure.small
        , Figure.mark Check 340 130 |> Figure.large
        , Figure.mark Check 400 130 |> Figure.huge
        , Figure.arrow ( 460, 120 ) ( 560, 120 )
        , Figure.arrow ( 460, 142 ) ( 560, 142 ) |> Figure.dashed |> Figure.tone Red
        , Figure.arrow ( 590, 142 ) ( 690, 142 ) |> Figure.bothWays |> Figure.tone Green
        , Figure.arrow ( 590, 120 ) ( 690, 120 ) |> Figure.labelled "labelled"
        , Figure.arrow ( 40, 200 ) ( 140, 170 ) |> Figure.bend 16 |> Figure.labelled "bend 16"
        , Figure.arrow ( 40, 216 ) ( 140, 246 ) |> Figure.bend -16 |> Figure.labelled "bend -16"
        , Figure.arrow ( 190, 172 ) ( 190, 246 ) |> Figure.labelled "down"
        , Figure.arrow ( 280, 196 ) ( 312, 196 ) |> Figure.bend 16 |> Figure.labelled "a loop" |> Figure.tone Grey
        , Figure.line [ ( 360, 180 ), ( 400, 240 ), ( 440, 180 ), ( 480, 240 ) ] |> Figure.tone Purple
        , Figure.line [ ( 500, 180 ), ( 540, 240 ), ( 580, 180 ) ] |> Figure.dashed
        , Figure.over 600 700 196 "over"
        , Figure.under 600 700 226 "under"
        , Figure.stack { x = 40, base = 420, width = 96 } [ ( "Push 3", Green ), ( "Push 2", Green ), ( "Push 1", Green ) ]
        , Figure.someStack { x = 170, base = 442, width = 96, height = 136 } "s"
        , Figure.paper 300 300 150 142
        , Figure.code 316 326 "a sheet of"
        , Figure.code 316 348 "paper, with"
        , Figure.code 316 370 "code on it"
        , Figure.cloud 480 300 130 80
        , Figure.words 545 340 "cloud" |> Figure.middle
        , Figure.seal 660 340 34
        , Figure.mark Check 660 340 |> Figure.large
        , Figure.tile 480 400 210 42 "marker over a tile" |> Figure.tone Blue
        , Figure.marker 492 410 80 22
        ]
