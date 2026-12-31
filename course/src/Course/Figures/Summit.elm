module Course.Figures.Summit exposing (oneRow)

{-| The picture of the summit lesson: one row of a real run, and what each of
the four branches has to say about it.
-}

import Course.Figure as Figure exposing (Figure, Mark(..), Shape, Tone(..))


{-| Where the character at `index` of a line of the run starts.
-}
column : Int -> Float
column index =
    44 + toFloat index * 7.2


{-| A stretch of a line of the run, starting at character `index`.
-}
printed : Float -> Int -> String -> Shape
printed y index text =
    Figure.code (column index) y text |> Figure.small


{-| The same, in the colour of the branch that explains it, and underlined.
-}
marked : Tone -> Float -> Int -> String -> Shape
marked colour y index text =
    Figure.group
        [ printed y index text |> Figure.bold |> Figure.tone colour
        , Figure.line [ ( column index, y + 10 ), ( column (index + String.length text), y + 10 ) ] |> Figure.tone colour
        ]


{-| The name of a branch, at the head of its row.
-}
branch : Tone -> Float -> String -> Shape
branch colour y name =
    Figure.tile 30 y 104 50 name |> Figure.tone colour |> Figure.solid


{-| A piece of code in a row.
-}
piece : Tone -> Float -> Float -> Float -> String -> Shape
piece colour x y w source =
    Figure.tile x (y + 2) w 26 source |> Figure.mono |> Figure.small |> Figure.tone colour


{-| What a piece stands for, written under it.
-}
under : Float -> Float -> String -> Shape
under x y text =
    Figure.words x (y + 42) text |> Figure.small |> Figure.middle


oneRow : Figure
oneRow =
    let
        run =
            [ Figure.tile 30 22 660 58 "" |> Figure.tone Grey
            , printed 40 0 "elm-prove check: PASS (5/5 verified, 5 Spec.Theorem)"
            , marked Orange 40 53 "[exact (mathematical Int)]"
            , marked Purple 62 2 "[OK]"
            , printed 62 9 "OperationLedgerProofs."
            , marked Blue 62 31 "terminalStaysTerminal"
            , printed 62 53 "[theorem]"
            , marked Purple 62 63 "(29 nodes, 71 spec steps)"
            ]

        stating y =
            [ branch Blue y "State it"
            , piece Blue 150 y 92 "st : Status"
            , piece Blue 246 y 86 "ev : Event"
            , under 241 y "every status, every event"
            , piece Blue 346 y 108 "isTerminal st"
            , under 400 y "if it is terminal"
            , piece Blue 468 y 222 "isTerminal (applyEvent ev st)"
            , under 579 y "still terminal after the event"
            ]

        proving y =
            [ branch Green y "Prove it"
            , piece Green 150 y 44 "auto" |> Figure.bold |> Figure.solid
            , Figure.arrow ( 198, y + 15 ) ( 222, y + 15 )
            , piece Grey 226 y 82 "Queued" |> Figure.ghost
            , piece Grey 312 y 82 "Running" |> Figure.ghost
            , under 310 y "ruled out by the condition"
            , piece Green 420 y 82 "Finished"
            , piece Green 506 y 82 "Cancelled"
            , Figure.arrow ( 592, y + 15 ) ( 616, y + 15 )
            , piece Green 620 y 50 "True" |> Figure.solid
            , under 545 y "run the code"
            ]

        tick x y label =
            Figure.group
                [ Figure.line [ ( x, y + 20 ), ( x, y + 28 ) ] |> Figure.tone Orange
                , Figure.code x (y + 9) label |> Figure.small |> Figure.middle
                ]

        finePrint y =
            [ branch Orange y "Fine print"
            , Figure.arrow ( 150, y + 24 ) ( 370, y + 24 ) |> Figure.bothWays |> Figure.tone Orange
            , tick 200 y "-2"
            , tick 230 y "-1"
            , tick 260 y "0"
            , tick 290 y "1"
            , tick 320 y "2"
            , under 260 y "exact: the integers of mathematics"
            , piece Orange 410 y 80 "safeStart"
            , Figure.arrow ( 494, y + 15 ) ( 530, y + 15 )
            , piece Orange 534 y 116 "startOperation"
            , Figure.mark Check 668 (y + 15) |> Figure.small
            , under 530 y "the contract, checked at its one call"
            ]

        trusting y =
            [ branch Purple y "Trust it"
            , Figure.tile 150 (y + 2) 86 26 "29 nodes" |> Figure.small |> Figure.tone Purple
            , under 193 y "the certificate"
            , Figure.arrow ( 240, y + 15 ) ( 264, y + 15 )
            , Figure.tile 268 (y + 2) 132 26 "71 kernel rules" |> Figure.small |> Figure.tone Purple
            , under 334 y "each one through step"
            , Figure.arrow ( 404, y + 15 ) ( 428, y + 15 )
            , Figure.sym 446 (y + 15) "⊢"
            , piece Purple 462 y 60 "goal" |> Figure.solid
            , under 484 y "nothing assumed"
            , Figure.arrow ( 526, y + 15 ) ( 550, y + 15 )
            , Figure.tile 554 (y + 2) 60 26 "[OK]" |> Figure.mono |> Figure.bold |> Figure.small |> Figure.tone Green |> Figure.solid
            , Figure.seal 652 (y + 15) 17
            , Figure.mark Check 652 (y + 15)
            ]
    in
    Figure.still "one-row"
        358
        { alt = "Two lines of a run: the PASS line, and the row for terminalStaysTerminal. Four parts are coloured, and under the run are four rows in the same colours. State it: every status and every event, if it is terminal, it is still terminal after the event. Prove it: auto splits into Queued, Running, Finished and Cancelled; two are ruled out by the condition, two run to True. Fine print: a number line for the integers of mathematics, and, from the last row of the run, the contract on startOperation checked at its one call in safeStart. Trust it: 29 nodes become 71 kernel rules, each goes through step, and the goal comes out with nothing assumed. That is the OK."
        , caption = "One row of the run, read with all four branches: what it says, how it was proved, for which integers, and why to believe it. The contract is the run's last row."
        }
        (run ++ stating 92 ++ proving 156 ++ finePrint 220 ++ trusting 284)
