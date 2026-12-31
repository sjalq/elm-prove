module Course.Figures.Stating exposing (claimAnatomy, conditionFence, everyInput, joiners, ledgerMachine, pushThenPop, testsSample, wroteVsMeant)

{-| The pictures of branch one.
-}

import Course.Figure as Figure exposing (Figure, Mark(..), Shape, Tone(..))


{-| A row of stacks on the ground, each a list of block labels, top first.
-}
row : Float -> List ( Float, List String ) -> List Shape
row base piles =
    piles
        |> List.map
            (\( x, blocks ) ->
                Figure.stack { x = x, base = base, width = 84 } (List.map (\label -> ( label, Blue )) blocks)
            )


{-| A sign above each stack of a row: the first for the stacks listed, the
second for the others.
-}
signs : Float -> List ( Float, List String ) -> Mark -> Mark -> List Int -> List Shape
signs base piles chosen others picked =
    piles
        |> List.indexedMap
            (\index ( x, blocks ) ->
                Figure.mark
                    (if List.member index picked then
                        chosen

                     else
                        others
                    )
                    (x + 42)
                    (base - toFloat (List.length blocks) * 38 - 18)
            )


testsSample : Figure
testsSample =
    let
        base =
            166

        piles =
            [ ( 30, [ "Push 7" ] )
            , ( 140, [ "Push 2", "Push 7" ] )
            , ( 250, [ "Push 9" ] )
            , ( 360, [ "Push 1", "Push 4", "Push 4" ] )
            , ( 470, [ "Push 0", "Push 3" ] )
            ]

        stacks =
            row base piles ++ [ Figure.mark Dots 618 (base - 16) |> Figure.large ]

        ticked =
            signs base piles Check Query
    in
    Figure.steps "tests-sample"
        250
        { alt = "A row of stacks that goes on without end. One test ticks one stack, more tests tick a few more, and a proof covers the whole row."
        , caption = "A test settles the stacks you ran it on. A proof settles the whole row."
        }
        [ ( "One test, one stack: `7` pushed onto an empty stack."
          , stacks ++ ticked [ 0 ] ++ [ Figure.under 20 124 212 "one test" ]
          )
        , ( "More tests tick more stacks. The row has no end, so there is always a stack you did not try."
          , stacks ++ ticked [ 0, 1, 2 ] ++ [ Figure.under 20 344 212 "three tests" ]
          )
        , ( "A proof does not go stack by stack. Its argument never says which stack, so it covers every one."
          , stacks
                ++ ticked [ 0, 1, 2, 3, 4 ]
                ++ [ Figure.under 20 660 212 "one argument, every stack" |> Figure.tone Green ]
          )
        ]


pushThenPop : Figure
pushThenPop =
    let
        pile =
            Figure.someStack { x = 300, base = 172, width = 120, height = 100 } "s"

        block x y =
            Figure.tile x y 120 34 "x"
                |> Figure.mono
                |> Figure.tone Blue
                |> Figure.solid
                |> Figure.key "x"

        move from to name =
            Figure.arrow from to
                |> Figure.bend 14
                |> Figure.labelled name
                |> Figure.mono
                |> Figure.tone Blue
    in
    Figure.steps "push-then-pop"
        240
        { alt = "A block named x and a dashed column named s. The block is put on top of the column, then taken off again, and both are as they were."
        , caption = "The whole argument, played with blocks. It never needed to know what `x` or `s` are, so it holds for every one of them."
        }
        [ ( "Take any element `x` and any stack `s`. Dashed means nobody has looked inside."
          , [ pile, block 70 105 ]
          )
        , ( "`push` puts `x` on top. It never asks what `x` or `s` are."
          , [ pile
            , block 300 34
            , move ( 196, 108 ) ( 292, 58 ) "push"
            , Figure.chip 360 206 "s |> Stack.push x"
            ]
          )
        , ( "`pop` takes the top off and hands back both: the same `x`, the same `s`."
          , [ pile
            , block 530 105
            , move ( 428, 58 ) ( 524, 108 ) "pop"
            , Figure.under 290 660 190 ""
            , Figure.chip 475 212 "Just ( x, s )"
            ]
          )
        ]


claimAnatomy : Figure
claimAnatomy =
    Figure.still "claim-anatomy"
        244
        { alt = "A claim drawn as a box with two slots. The first slot holds the statement, built with equal from two expressions. The second slot is for the reason. It holds todo and is drawn as an empty hole."
        , caption = "A claim is a statement and a reason, side by side. `todo` leaves the reason open, so the prover reads the statement back and says what is missing."
        }
        [ Figure.tile 30 24 660 164 "" |> Figure.tone Blue
        , Figure.code 50 48 "claim" |> Figure.bold |> Figure.large |> Figure.tone Blue
        , Figure.code 670 48 "Proof" |> Figure.end |> Figure.tone Grey
        , Figure.tile 50 68 420 104 "" |> Figure.outline |> Figure.tone Blue
        , Figure.code 66 88 "equal" |> Figure.bold
        , Figure.code 454 88 "Prop" |> Figure.end |> Figure.tone Grey
        , Figure.chip 260 116 "Empty |> Stack.push 7 |> Stack.pop"
        , Figure.chip 260 150 "Just ( 7, Empty )"
        , Figure.tile 490 68 180 104 "todo" |> Figure.mono |> Figure.large |> Figure.ghost |> Figure.tone Grey
        , Figure.note 260 216 "the statement" |> Figure.middle
        , Figure.note 580 216 "the reason: none yet" |> Figure.middle
        ]


everyInput : Figure
everyInput =
    let
        place =
            { x = 110, base = 176, width = 110 }

        top y label =
            Figure.tile place.x y place.width 34 label
                |> Figure.mono
                |> Figure.tone Blue
                |> Figure.solid
                |> Figure.key "top"

        wrote source =
            [ Figure.words 290 44 "you write" |> Figure.small |> Figure.tone Grey
            , Figure.chipFrom 290 72 source
            ]

        reads chips =
            (Figure.words 290 128 "the prover reads" |> Figure.small |> Figure.tone Grey)
                :: (chips
                        |> List.foldl
                            (\source ( left, drawn ) ->
                                ( left + Figure.chipWidth source + 8
                                , (Figure.chipFrom left 156 source |> Figure.tone Blue) :: drawn
                                )
                            )
                            ( 290, [] )
                        |> Tuple.second
                   )
    in
    Figure.steps "every-input"
        226
        { alt = "A stack of one block, Push 7 on Empty. First the 7 becomes x, then Empty becomes a dashed column named s. Each change puts one upside-down A in front of what the prover reads."
        , caption = "Every value you turn into a parameter widens the claim, and shows up as one `∀` in the goal."
        }
        [ ( "The claim as it stood: one element, one stack."
          , Figure.stack place []
                :: top (place.base - 38) "Push 7"
                :: wrote "Empty |> Stack.push 7 |> Stack.pop"
                ++ reads []
                ++ [ Figure.words 290 156 "no parameters, so no ∀ in front" ]
          )
        , ( "Make `7` a parameter `x`. The claim now covers every element, still on the empty stack."
          , Figure.stack place []
                :: (top (place.base - 38) "Push x" |> Figure.ghost)
                :: wrote "Empty |> Stack.push x |> Stack.pop"
                ++ reads [ "∀x : a." ]
          )
        , ( "Make `Empty` a parameter `s`. Now it covers every element on every stack."
          , Figure.someStack { x = place.x, base = place.base + 22, width = place.width, height = 98 } "s"
                :: (top (place.base + 22 - 98 - 38) "Push x" |> Figure.ghost)
                :: wrote "s |> Stack.push x |> Stack.pop"
                ++ reads [ "∀x : a.", "∀s : Stack.Stack(a)." ]
          )
        ]


{-| The ledger's four statuses and the events that move an operation from one
to the next. `start` is the colour of the arrow for `Start`.
-}
machine : Tone -> List Shape
machine start =
    let
        status x y name =
            Figure.tile x y 120 36 name
                |> Figure.mono
                |> Figure.pill
                |> Figure.tone Blue

        loop from to =
            Figure.arrow from to
                |> Figure.bend 14
                |> Figure.labelled "any event"
                |> Figure.tone Grey
    in
    [ status 50 74 "Queued"
    , status 260 74 "Running"
    , status 540 74 "Finished" |> Figure.solid
    , status 540 200 "Cancelled" |> Figure.solid
    , Figure.arrow ( 173, 92 ) ( 257, 92 ) |> Figure.labelled "Start" |> Figure.mono |> Figure.tone start
    , Figure.arrow ( 383, 92 ) ( 537, 92 ) |> Figure.labelled "Complete" |> Figure.mono
    , Figure.line [ ( 110, 114 ), ( 110, 218 ), ( 320, 218 ) ]
    , Figure.line [ ( 320, 114 ), ( 320, 218 ) ]
    , Figure.arrow ( 320, 218 ) ( 537, 218 ) |> Figure.labelled "Cancel, ClearHistory" |> Figure.mono
    , loop ( 584, 72 ) ( 616, 72 )
    , loop ( 616, 241 ) ( 584, 241 )
    ]


ledgerMachine : Figure
ledgerMachine =
    Figure.still "ledger-machine"
        300
        { alt = "Four statuses as tokens: Queued, Running, Finished and Cancelled. Start leads from Queued to Running, Complete from Running to Finished, and Cancel or ClearHistory from either to Cancelled. Finished and Cancelled only have arrows back to themselves."
        , caption = "The ledger. The two filled statuses are the terminal ones: every event leaves them where they are."
        }
        (machine Ink)


conditionFence : Figure
conditionFence =
    Figure.steps "condition-fence"
        300
        { alt = "The ledger again. Without a condition the claim fails at Queued, which Start moves to Running. With the condition, a dashed fence goes round Finished and Cancelled, and the claim holds for both."
        , caption = "A condition is a fence. Inside it the claim has to hold. Outside it the claim says nothing, so nothing out there can make it false."
        }
        [ ( "Say it about every status and it is false: `Start` takes `Queued` to `Running`, and `Running` is not terminal."
          , machine Red
                ++ [ Figure.mark Cross 380 74
                   , Figure.note 334 140 "not terminal" |> Figure.tone Red
                   ]
          )
        , ( "`when (st |> isTerminal)` puts a fence round the statuses the claim is about. Inside it, the claim holds."
          , (Figure.tile 510 22 190 264 "" |> Figure.ghost |> Figure.tone Blue)
                :: machine Ink
                ++ [ Figure.code 605 158 "st |> isTerminal" |> Figure.middle |> Figure.small |> Figure.tone Blue
                   , Figure.mark Check 660 74
                   , Figure.mark Check 660 200
                   , Figure.note 126 150 "outside the fence\nnothing is promised" |> Figure.tone Grey
                   ]
          )
        ]


joiners : Figure
joiners =
    let
        columns =
            [ ( 300, "and p q", "p /\\ q" )
            , ( 440, "or p q", "p \\/ q" )
            , ( 590, "implies p q", "p => q" )
            ]

        rows =
            [ ( 128, True, True )
            , ( 168, True, False )
            , ( 208, False, True )
            , ( 248, False, False )
            ]

        sign holds =
            if holds then
                Check

            else
                Cross

        results p q =
            [ p && q, p || q, not p || q ]
    in
    Figure.still "joiners"
        300
        { alt = "A table of ticks and crosses. Each of its four rows is one way p and q can turn out. Three columns show whether and, or and implies hold in that row. Implies only fails in the row where p holds and q does not."
        , caption = "Each row is one way `p` and `q` can turn out. `implies p q` fails in one row only: `p` holds and `q` does not."
        }
        ([ Figure.line [ ( 40, 104 ), ( 680, 104 ) ] |> Figure.tone Grey
         , Figure.line [ ( 230, 30 ), ( 230, 268 ) ] |> Figure.tone Grey
         , Figure.code 90 54 "p" |> Figure.middle |> Figure.bold |> Figure.large
         , Figure.code 170 54 "q" |> Figure.middle |> Figure.bold |> Figure.large
         , Figure.note 590 284 "holds whenever p fails" |> Figure.middle
         ]
            ++ List.concatMap
                (\( x, wrote, printed ) ->
                    [ Figure.chip x 50 wrote |> Figure.tone Blue
                    , Figure.code x 84 printed |> Figure.middle |> Figure.small |> Figure.tone Grey
                    ]
                )
                columns
            ++ List.concatMap
                (\( y, p, q ) ->
                    [ Figure.mark (sign p) 90 y |> Figure.small
                    , Figure.mark (sign q) 170 y |> Figure.small
                    ]
                        ++ List.map2 (\( x, _, _ ) holds -> Figure.mark (sign holds) x y) columns (results p q)
                )
                rows
            ++ [ Figure.marker 546 190 88 76 ]
        )


wroteVsMeant : Figure
wroteVsMeant =
    let
        base =
            182

        piles =
            [ ( 30, [ "Push 7" ] )
            , ( 140, [ "Push 2" ] )
            , ( 250, [ "Push 9" ] )
            , ( 380, [ "Push 1", "Push 4" ] )
            , ( 490, [ "Push 0", "Push 3", "Push 8" ] )
            ]
    in
    Figure.still "wrote-vs-meant"
        290
        { alt = "A row of stacks. The first three are one block high, and a bracket marked what you wrote covers only those. The taller stacks carry question marks. A wider bracket marked what you meant covers the whole row."
        , caption = "With `Empty` left fixed, the claim covers stacks of one block. Proving it proves that much and no more."
        }
        (row base piles
            ++ signs base piles Check Query [ 0, 1, 2 ]
            ++ [ Figure.mark Dots 628 (base - 16) |> Figure.large
               , Figure.note 474 30 "no proof covers these" |> Figure.middle
               , Figure.under 20 344 224 "what you wrote" |> Figure.tone Green
               , Figure.under 20 680 256 "what you meant"
               ]
        )
