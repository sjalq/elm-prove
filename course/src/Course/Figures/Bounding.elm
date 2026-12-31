module Course.Figures.Bounding exposing (checkPrintout, contractFence, measureBars, oneBlockShorter, passCovers, returnsOrLoops, threeInts, weaveSwaps, zeroIsOne)

{-| The pictures of branch three.
-}

import Course.Figure as Figure exposing (Figure, Mark(..), Shape, Tone(..))


{-| How wide one character of code is drawn, and one character of small code.
-}
glyph : Float
glyph =
    8.4


smallGlyph : Float
smallGlyph =
    7.2


{-| A bracket on its side, to the right of a stretch of the drawing.
-}
beside : Float -> Float -> Float -> Shape
beside x top bottom =
    Figure.line [ ( x - 6, top ), ( x, top ), ( x, bottom ), ( x - 6, bottom ) ]


{-| Lines of small code, one under the other. Each line is how many characters
it is indented, and its text: a run of spaces would not keep its width.
-}
listing : Float -> Float -> List ( Int, String ) -> List Shape
listing left top lines =
    List.indexedMap
        (\index ( indent, source ) ->
            Figure.code (left + toFloat indent * smallGlyph) (top + toFloat index * 18) source
                |> Figure.small
        )
        lines



-- RUNNING ELM-PROVE


checkPrintout : Figure
checkPrintout =
    let
        first =
            "elm-prove check: PASS (5/5 verified) [exact (mathematical Int)]"

        proofs =
            [ ( "StackProofs.roundTrip", "(3 nodes)" )
            , ( "StackProofs.peekPush", "(3 nodes)" )
            , ( "StackProofs.appendEmpty", "(12 nodes)" )
            , ( "StackProofs.appendAssoc", "(14 nodes)" )
            , ( "StackProofs.sizeAppend", "(95 nodes)" )
            ]

        at column =
            60 + column * glyph

        row index ( name, size ) =
            let
                y =
                    128 + toFloat index * 22

                after =
                    toFloat (String.length name) + 10
            in
            [ Figure.code (at 2) y "[OK]"
            , Figure.code (at 9) y name
            , Figure.code (at after) y "[theorem]"
            , Figure.code (at (after + 10)) y size
            ]

        -- a bracket over a part of the first line, and a line up to its note
        above from to =
            [ Figure.over (at from) (at to) 85 ""
            , Figure.line [ ( at ((from + to) / 2), 85 ), ( at ((from + to) / 2), 54 ) ]
            ]
                |> List.map (Figure.tone Orange)

        -- a bracket under a part of the last row, and a line down to its note
        below from to reach =
            [ Figure.under (at from) (at to) 232 ""
            , Figure.line [ ( at ((from + to) / 2), 232 ), ( at ((from + to) / 2), reach ) ]
            ]
                |> List.map (Figure.tone Orange)
    in
    Figure.still "check-printout"
        318
        { alt = "The printout of elm-prove check for the stack example, on a sheet of paper. Hand notes point at the parts of its first line and of its last row, and say what each part means."
        , caption = "One row per proof, and a first line that adds the rows up. Learn the parts of one row and you can read them all."
        }
        (Figure.paper 40 70 640 184
            :: Figure.code 60 100 first
            :: Figure.highlight 50 100 first "PASS"
            :: List.concat (List.indexedMap row proofs)
            ++ above 17 21
            ++ above 22 36
            ++ above 37 63
            ++ below 2 6 258
            ++ below 9 31 282
            ++ below 32 41 258
            ++ below 42 52 282
            ++ [ Figure.note 226 40 "no row is [FAIL]" |> Figure.end
               , Figure.note 262 40 "the rows, added up"
               , Figure.note 442 40 "kept for Which integers?" |> Figure.tone Grey
               , Figure.mark Check (at 4) 272
               , Figure.note (at 20) 296 "module, then the name of the proof" |> Figure.middle
               , Figure.note (at 36.5) 272 "from a claim" |> Figure.middle
               , Figure.note (at 47) 296 "size of the proof" |> Figure.middle
               , beside 522 118 226
               , Figure.note 534 172 "one row\nper proof"
               ]
        )



-- WHY FUNCTIONS MUST END


returnsOrLoops : Figure
returnsOrLoops =
    Figure.still "returns-or-loops"
        216
        { alt = "Two calls. Stack.size s has an arrow marked returns that ends in a solid block, an integer. bad n runs to 1 + bad n, which needs bad n again, and the place for its result stays empty."
        , caption = "A call that returns stands for a value, and the prover may reason about that value. `bad n` only ever leads back to itself, so there is no value to reason about."
        }
        [ Figure.chipFrom 40 50 "Stack.size s" |> Figure.tone Orange
        , Figure.arrow ( 170, 50 ) ( 546, 50 ) |> Figure.labelled "returns, for every stack"
        , Figure.tile 554 30 126 40 "an integer" |> Figure.tone Orange |> Figure.solid
        , Figure.chipFrom 40 128 "bad n" |> Figure.tone Orange
        , Figure.arrow ( 110, 128 ) ( 196, 128 ) |> Figure.labelled "runs to"
        , Figure.chipFrom 204 128 "1 + bad n" |> Figure.tone Orange
        , Figure.highlight 204 128 "1 + bad n" "bad n"
        , Figure.arrow ( 270, 146 ) ( 71, 146 )
            |> Figure.bend 30
            |> Figure.labelled "and that needs bad n again"
            |> Figure.tone Orange
        , Figure.arrow ( 310, 128 ) ( 546, 128 )
            |> Figure.dashed
            |> Figure.labelled "never returns"
            |> Figure.tone Grey
        , Figure.tile 554 108 126 40 "no integer" |> Figure.tone Grey |> Figure.ghost
        ]


zeroIsOne : Figure
zeroIsOne =
    let
        scale =
            [ Figure.line [ ( 60, 216 ), ( 660, 216 ) ] |> Figure.tone Grey
            , Figure.path "M360 153 L332 216 H388 Z" |> Figure.soft |> Figure.tone Grey
            , Figure.tile 100 138 520 12 "" |> Figure.solid
            ]

        call name x y =
            Figure.tile x y 120 40 "bad n"
                |> Figure.mono
                |> Figure.tone Orange
                |> Figure.key name

        one y =
            Figure.tile 488 y 44 40 "1"
                |> Figure.mono
                |> Figure.solid
                |> Figure.key "one"
    in
    Figure.steps "zero-is-one"
        250
        { alt = "A plank balanced on a point. On the left stands a block marked bad n. On the right stands the same block with a block marked 1 on top. Then the bad n blocks are taken off both sides, and the plank is still level: nothing on the left, 1 on the right."
        , caption = "Treat a call that never returns as a number, and ordinary arithmetic turns its definition into `0 == 1`. From there every number equals every other."
        }
        [ ( "Take `bad n` for a number anyway: a block with some weight. By its own definition the two sides are equal, so they balance."
          , scale
                ++ [ call "left" 150 94 |> Figure.solid
                   , call "right" 450 94 |> Figure.solid
                   , one 50
                   , Figure.chip 360 30 "bad n == 1 + bad n"
                   ]
          )
        , ( "Take the block off both sides, as you may with numbers. They still balance, and that says `0 == 1`."
          , scale
                ++ [ call "left" 150 172 |> Figure.ghost
                   , call "right" 450 172 |> Figure.ghost
                   , one 94
                   , Figure.chip 360 30 "0 == 1" |> Figure.tone Red
                   , Figure.mark Cross 416 30
                   , Figure.note 210 114 "nothing left" |> Figure.middle
                   , Figure.note 360 234 "taken off both sides" |> Figure.middle
                   ]
          )
        ]



-- RECURSION THAT MUST STOP


oneBlockShorter : Figure
oneBlockShorter =
    let
        base =
            178

        piles =
            [ ( 50, [ "Push 2", "Push 7", "Push 4" ] )
            , ( 220, [ "Push 7", "Push 4" ] )
            , ( 390, [ "Push 4" ] )
            , ( 560, [] )
            ]

        -- one stack, in the frame where call number `now` is the one running
        pile now index ( x, blocks ) =
            let
                count =
                    List.length blocks

                handedOn =
                    index < now

                painted shape =
                    if index <= now then
                        shape |> Figure.tone Orange |> Figure.solid

                    else
                        shape |> Figure.tone Grey |> Figure.ghost

                block place label =
                    let
                        y =
                            base - toFloat (count - place) * 38
                    in
                    if place == 0 then
                        Figure.tile x
                            (if handedOn then
                                y - 14

                             else
                                y
                            )
                            90
                            34
                            label
                            |> Figure.mono
                            |> painted
                            |> Figure.key ("top of " ++ String.fromInt index)

                    else
                        Figure.tile x y 90 34 label |> Figure.mono |> painted

                top =
                    base - toFloat (count - 1) * 38

                middle =
                    (top + base + 22) / 2
            in
            Figure.stack { x = x, base = base, width = 90 } []
                :: List.indexedMap block blocks
                ++ [ Figure.words (x + 45) (base + 40) ("call " ++ String.fromInt (index + 1))
                        |> Figure.middle
                        |> Figure.small
                        |> Figure.tone
                            (if index == now then
                                Ink

                             else
                                Grey
                            )
                   ]
                ++ (if handedOn then
                        [ beside (x + 108) top (base + 22)
                        , Figure.arrow ( x + 114, middle ) ( x + 156, middle )
                            |> Figure.labelled "rest"
                            |> Figure.mono
                        ]

                    else
                        []
                   )

        branch =
            "Push _ rest -> 1 + size rest"

        frame now =
            List.concat (List.indexedMap (pile now) piles)
    in
    Figure.steps "one-block-shorter"
        238
        { alt = "Four stacks in a row, one for each call of size. The first has three blocks, the next two, the next one, and the last is the bare plate, Empty. An arrow marked rest leads from the lower part of each stack to the next one."
        , caption = "Each call is handed a piece of what the call before had. A piece is smaller than the whole, so the calls run out. The prover reads that off the code's shape, without running it."
        }
        [ ( "`size` is handed a stack of three blocks. The dashed stacks are the calls still to come."
          , frame 0
                ++ [ Figure.chipFrom 424 40 branch ]
          )
        , ( "Its `case` takes the top block off, and the recursive call gets `rest`: the same stack, one block shorter."
          , frame 1
                ++ [ Figure.chipFrom 424 40 branch
                   , Figure.highlight 424 40 branch "size rest"
                   ]
          )
        , ( "The second call does the same. What it hands on is a piece of what it got, so it is smaller again."
          , frame 2
                ++ [ Figure.chipFrom 424 40 branch
                   , Figure.highlight 424 40 branch "size rest"
                   ]
          )
        , ( "The third hands on `Empty`. Nothing to take off there, so no further call. A stack has finitely many blocks, so every run gets here."
          , frame 3
                ++ [ Figure.chip 605 40 "Empty -> 0"
                   , Figure.mark Check 605 156
                   , Figure.note 605 110 "nothing to take off:\nno call" |> Figure.middle
                   ]
          )
        ]


weaveSwaps : Figure
weaveSwaps =
    let
        places =
            [ Figure.tile 190 46 380 48 "" |> Figure.tone Grey
            , Figure.tile 190 106 380 48 "" |> Figure.tone Grey
            , Figure.words 172 70 "first parameter" |> Figure.end |> Figure.bold
            , Figure.words 172 130 "second parameter" |> Figure.end |> Figure.bold
            , Figure.tile 606 76 76 48 "" |> Figure.tone Grey |> Figure.ghost
            , Figure.words 644 142 "the result" |> Figure.middle |> Figure.small |> Figure.tone Grey
            ]

        list name colour width x y =
            Figure.tile x y width 34 name
                |> Figure.mono
                |> Figure.tone colour
                |> Figure.ghost
                |> Figure.key name

        head x y =
            Figure.tile x y 44 34 "x"
                |> Figure.mono
                |> Figure.tone Orange
                |> Figure.solid
                |> Figure.key "x"
    in
    Figure.steps "weave-swaps"
        178
        { alt = "Two places, one for each parameter of weave. At first the first place holds x followed by the list xt, and the second place holds the list ys. In the next call ys is in the first place and xt in the second, and x has gone to the result."
        , caption = "Every call of `weave` drops one element, but it also swaps the lists. The prover wants one parameter that gets a piece of its own old value at every call, and neither does."
        }
        [ ( "One call of `weave`, in the branch for `x :: xt`: the first list is `x` and then `xt`, and `ys` is in second place."
          , places
                ++ [ Figure.code 198 26 "weave xs ys"
                   , Figure.words 302 26 "where xs is x :: xt" |> Figure.small |> Figure.tone Grey
                   , head 198 53
                   , list "xt" Orange 130 248 53
                   , list "ys" Ink 200 198 113
                   ]
          )
        , ( "The call it makes is `weave ys xt`. Each list now sits in the other place, so neither parameter holds a piece of its old value."
          , places
                ++ [ Figure.code 198 26 "weave ys xt"
                   , Figure.words 302 26 "the call it makes" |> Figure.small |> Figure.tone Grey
                   , head 622 83
                   , list "ys" Ink 200 198 53
                   , list "xt" Orange 130 198 113
                   , Figure.mark Query 546 70
                   , Figure.mark Query 546 130
                   , Figure.note 526 70 "not a piece of xs" |> Figure.end |> Figure.tone Grey
                   , Figure.note 526 130 "not a piece of ys" |> Figure.end |> Figure.tone Grey
                   ]
          )
        ]



-- MEASURES


measureBars : Figure
measureBars =
    let
        goal =
            "(n <= 0) == False => ((0 <= n) == True /\\ ((n - 1) < n) == True)"

        ground =
            226

        unit =
            46

        calls =
            [ ( 150, 3, "countDown 3 0" )
            , ( 290, 2, "countDown 2 1" )
            , ( 430, 1, "countDown 1 2" )
            , ( 570, 0, "countDown 0 3" )
            ]

        bar ( x, n, call ) =
            [ if n > 0 then
                Figure.tile (x - 36) (ground - toFloat n * unit) 72 (toFloat n * unit - 4) (String.fromInt n)
                    |> Figure.mono
                    |> Figure.bold
                    |> Figure.large
                    |> Figure.tone Orange
                    |> Figure.solid

              else
                Figure.code x (ground - 18) "0"
                    |> Figure.middle
                    |> Figure.bold
                    |> Figure.large
                    |> Figure.tone Orange
            , Figure.code x (ground + 18) call |> Figure.middle |> Figure.small
            ]

        chart =
            Figure.code 92 30 goal
                :: Figure.line [ ( 70, ground ), ( 650, ground ) ]
                :: List.concatMap bar calls
                ++ [ Figure.under 102 478 (ground + 36) "about to call itself"
                   , Figure.under 522 618 (ground + 36) "returns acc"
                   ]

        lit part =
            Figure.highlight 82 30 goal part

        floorMark =
            Figure.marker 70 (ground - 6) 580 12

        -- from the top of one bar down to the top of the next
        drop index =
            Figure.arrow
                ( 192 + toFloat index * 140, ground - toFloat (3 - index) * unit + 2 )
                ( 250 + toFloat index * 140, ground - toFloat (2 - index) * unit - 4 )
                |> Figure.tone Orange
    in
    Figure.steps "measure-bars"
        296
        { alt = "A bar chart with a floor at zero. Four bars, one for each call of countDown 3 0, show n: 3, 2, 1 and 0. Each bar is shorter than the one before, and none reaches below the floor. Above the chart is the goal, and each step marks the part of it that the chart shows."
        , caption = "A measure turns _does it stop?_ into two facts about a number: it is never negative, and every call makes it smaller."
        }
        [ ( "The goal, without its two `∀`s. To read it, picture `countDown 3 0`: one bar for each call, as tall as `n`."
          , chart
          )
        , ( "`(n <= 0) == False =>` narrows it to where the function is about to call itself. Once `n` is `0` it just returns `acc`."
          , chart
                ++ [ lit "(n <= 0) == False =>"
                   , Figure.marker 216 (ground + 42) 148 20
                   ]
          )
        , ( "`(0 <= n) == True`: the measure is not negative. No bar reaches below the floor."
          , chart
                ++ [ lit "(0 <= n) == True"
                   , floorMark
                   ]
          )
        , ( "`((n - 1) < n) == True`: the call it makes has a shorter bar. Shorter every time, and a floor under them: the calls stop."
          , chart
                ++ [ lit "((n - 1) < n) == True"
                   , floorMark
                   , drop 0
                   , drop 1
                   , drop 2
                   , Figure.note 404 96 "one shorter at every call"
                   ]
          )
        ]



-- CONTRACTS


contractFence : Figure
contractFence =
    let
        contract =
            "requires (op |> isQueued) (op |> startOperation)"

        at column =
            177 + column * smallGlyph

        fence =
            [ Figure.tile 262 74 216 176 "" |> Figure.tone Orange |> Figure.ghost
            , Figure.code 364 94 "op |> isQueued" |> Figure.middle |> Figure.small |> Figure.tone Orange
            , Figure.tile 282 129 176 44 "startOperation" |> Figure.mono |> Figure.tone Orange |> Figure.solid
            , Figure.arrow ( 370, 180 ) ( 370, 200 )
            , Figure.tile 320 204 100 30 "Running" |> Figure.mono |> Figure.pill
            , Figure.code 177 28 contract |> Figure.small
            , Figure.under (at 9) (at 25) 42 "" |> Figure.tone Orange
            , Figure.under (at 26) (at 48) 42 "" |> Figure.tone Orange
            , Figure.arrow ( at 17, 42 ) ( at 17, 70 ) |> Figure.tone Orange
            , Figure.arrow ( at 37, 42 ) ( at 37, 125 ) |> Figure.tone Orange
            , Figure.note (at 17 - 10) 58 "the condition" |> Figure.end
            , Figure.note (at 37 + 10) 58 "which function"
            ]

        -- a call nobody has looked at yet, stopped at the fence. The slight
        -- bend keeps the label above the arrow whichever way it points.
        waiting from to =
            [ Figure.arrow ( from, 151 ) ( to, 151 )
                |> Figure.bend
                    (if from < to then
                        0.1

                     else
                        -0.1
                    )
                |> Figure.dashed
                |> Figure.labelled "a call"
                |> Figure.tone Grey
            ]

        guarded =
            Figure.paper 20 93 204 116
                :: listing 32
                    115
                    [ ( 0, "safeStart op =" )
                    , ( 4, "if isQueued op then" )
                    , ( 8, "startOperation op" )
                    , ( 4, "else" )
                    , ( 8, "op" )
                    ]
                ++ [ Figure.marker (32 + 4 * smallGlyph - 3) 123 (19 * smallGlyph + 6) 20
                   , Figure.arrow ( 228, 151 ) ( 250, 151 )
                   , Figure.mark Check 262 151
                   , Figure.code 20 228 "@ OperationLedger.safeStart#1" |> Figure.small |> Figure.tone Grey
                   ]

        unguarded =
            Figure.paper 520 122 180 58
                :: listing 532
                    142
                    [ ( 0, "quickStart op =" )
                    , ( 4, "startOperation op" )
                    ]
                ++ [ Figure.arrow ( 516, 151 ) ( 490, 151 )
                   , Figure.mark Cross 478 151
                   , Figure.note 610 104 "a new caller" |> Figure.middle
                   , Figure.code 520 200 "@ Shortcuts.quickStart#2" |> Figure.small |> Figure.tone Grey
                   ]
    in
    Figure.steps "contract-fence"
        270
        { alt = "A dashed fence round the function startOperation, which turns an operation to Running. Above it is the requires line: its first argument points at the fence and its second at the function. From the left, a call inside if isQueued op then crosses the fence with a tick. From the right, a call with no guard is stopped at the fence with a cross."
        , caption = "A contract is a fence round a function. Every call has to show the condition where it stands, so the rule is checked at each caller and never has to be remembered."
        }
        [ ( "`requires` puts a fence round `startOperation`: its first argument is the condition, its second says which function. A call gets in only where the condition holds."
          , fence
                ++ waiting 110 250
                ++ waiting 630 490
                ++ [ Figure.mark Lock 262 151, Figure.mark Lock 478 151 ]
          )
        , ( "The prover opens one goal for every call it finds. `safeStart` calls inside `if isQueued op then`, so the condition is known there: the goal holds."
          , fence
                ++ guarded
                ++ waiting 630 490
                ++ [ Figure.mark Lock 478 151 ]
          )
        , ( "Later somebody adds a caller with no guard. Its goal fails, and so does the run, until that call is guarded."
          , fence ++ guarded ++ unguarded
          )
        ]



-- WHICH INTEGERS?


threeInts : Figure
threeInts =
    let
        tick colour x y =
            Figure.line [ ( x, y - 5 ), ( x, y + 5 ) ] |> Figure.tone colour

        hop colour from to =
            Figure.arrow from to
                |> Figure.labelled "+ 1"
                |> Figure.mono
                |> Figure.tone colour
    in
    Figure.still "three-ints"
        316
        { alt = "Three number lines, one for each target. The line for exact runs on in both directions. The line for js is solid up to 9007199254740991 and dashed after it, and one step past that edge adding 1 leads back to the same number. The line for eco-native has two ends, and adding 1 at the largest number leads round to the smallest."
        , caption = "Three meanings of `Int`. `x < x + 1` holds everywhere on the first line. On each of the other two there is a place where one more does not get you a bigger number."
        }
        ([ Figure.chipFrom 30 26 "x < x + 1"
         , Figure.note 136 26 "for every x?"

         -- exact
         , Figure.chipFrom 30 84 "exact" |> Figure.tone Orange
         , Figure.mark Check 164 84
         , Figure.arrow ( 200, 84 ) ( 692, 84 ) |> Figure.bothWays
         , Figure.code 410 104 "x" |> Figure.middle
         , Figure.code 480 104 "x + 1" |> Figure.middle
         , hop Green ( 410, 74 ) ( 480, 74 ) |> Figure.bend 14
         , Figure.note 540 58 "no largest number"

         -- js
         , Figure.chipFrom 30 176 "js" |> Figure.tone Orange
         , Figure.mark Cross 164 176
         , Figure.line [ ( 200, 176 ), ( 410, 176 ) ]
         , Figure.line [ ( 410, 176 ), ( 692, 176 ) ] |> Figure.dashed |> Figure.tone Grey
         , Figure.line [ ( 410, 166 ), ( 410, 186 ) ] |> Figure.tone Orange
         , Figure.code 410 200 "9007199254740991" |> Figure.middle
         , Figure.words 280 198 "exact in here" |> Figure.middle |> Figure.small |> Figure.tone Grey
         , tick Grey 480 176
         , Figure.path "M476 168 C446 120 514 116 490 155" |> Figure.tone Red
         , Figure.arrow ( 490, 155 ) ( 484.2, 166.5 ) |> Figure.tone Red
         , Figure.code 452 140 "+ 1" |> Figure.end |> Figure.small |> Figure.bold |> Figure.tone Red
         , Figure.note 526 140 "here x + 1 can\ncome out as x"

         -- eco-native
         , Figure.chipFrom 30 274 "eco-native" |> Figure.tone Orange
         , Figure.mark Cross 164 274
         , Figure.line [ ( 230, 274 ), ( 662, 274 ) ]
         , Figure.line [ ( 230, 264 ), ( 230, 284 ) ] |> Figure.tone Orange
         , Figure.line [ ( 662, 264 ), ( 662, 284 ) ] |> Figure.tone Orange
         , Figure.words 230 296 "smallest" |> Figure.middle |> Figure.small |> Figure.tone Grey
         , Figure.words 662 296 "largest" |> Figure.middle |> Figure.small |> Figure.tone Grey
         , hop Red ( 662, 262 ) ( 230, 262 ) |> Figure.bend -20
         , Figure.note 446 296 "one past the largest is the smallest" |> Figure.middle
         ]
            ++ List.map (\x -> tick Ink x 84) [ 270, 340, 410, 480, 550, 620 ]
            ++ List.map (\x -> tick Ink x 176) [ 270, 340 ]
        )



-- KNOW WHAT PASS COVERS


passCovers : Figure
passCovers =
    let
        proofs =
            [ "roundTrip", "peekPush", "appendEmpty", "appendAssoc", "sizeAppend" ]

        row index name =
            let
                y =
                    116 + toFloat index * 22
            in
            [ Figure.mark Check 232 y |> Figure.small
            , Figure.code 250 y name
            ]

        -- something the stamp does not cover: a dashed plate, and what it is
        plate x y source words =
            [ Figure.chip x y source |> Figure.tone Grey |> Figure.ghost
            , Figure.words x (y + 26) words |> Figure.middle |> Figure.small |> Figure.tone Grey
            , Figure.mark Query (x + Figure.chipWidth source / 2 + 2) (y - 14) |> Figure.small
            ]

        unsaid x y words =
            [ Figure.tile (x - 80) y 160 48 words |> Figure.regular |> Figure.tone Grey |> Figure.ghost
            , Figure.mark Query (x + 80) y |> Figure.small
            ]
    in
    Figure.still "pass-covers"
        330
        { alt = "A line drawn round what PASS covers, with a stamp inside it: the five listed claims, each for every input, the integers named in the brackets, and the code as it is now. Outside the line, dashed and grey: what you meant, a function no claim mentions, speed and memory, other integers, a contract nobody calls, and ports, HTTP and the DOM."
        , caption = "A `PASS` is a stamp on what is inside the line, and on nothing else. What lies outside is not false. It is just not covered."
        }
        ([ Figure.tile 205 20 310 290 "" |> Figure.tone Green |> Figure.outline
         , Figure.seal 252 62 30
         , Figure.mark Check 252 62 |> Figure.large
         , Figure.words 298 52 "PASS" |> Figure.large |> Figure.bold |> Figure.tone Green
         , Figure.code 298 76 "(5/5 verified)" |> Figure.small
         , beside 370 106 214
         , Figure.note 382 160 "each one, for\nevery input"
         , Figure.note 360 234 "on these integers" |> Figure.middle
         , Figure.chip 360 260 "[exact (mathematical Int)]"
         , Figure.note 360 290 "and the code as it is now" |> Figure.middle

         -- outside the line
         , Figure.cloud 22 29 160 66
         , Figure.words 102 62 "what you meant" |> Figure.middle |> Figure.tone Grey
         , Figure.mark Query 176 36 |> Figure.small
         ]
            ++ List.concat (List.indexedMap row proofs)
            ++ unsaid 102 141 "a function no\nclaim mentions"
            ++ unsaid 102 244 "speed, memory"
            ++ plate 617 52 "--target=js" "other integers"
            ++ plate 617 155 "[REGISTERED]" "a contract nobody calls"
            ++ unsaid 617 244 "ports, HTTP,\nthe DOM"
        )
