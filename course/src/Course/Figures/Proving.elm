module Course.Figures.Proving exposing (bothBranches, bothSides, findReplace, leansOn, noBranch, oneBlockLower, readInwards, runByHand, runWithNames, threeAttempts)

{-| The pictures of branch two, from running code by hand up to induction.

Three things come back in picture after picture. A run is a column of lines
of code, each joined to the next by an arrow that carries one numbered token
per step. A value is drawn as the thing: a block, a plate, a dashed column
for a stack nobody has looked inside. And a `case` is a fork with one road
per constructor.

-}

import Course.Figure as Figure exposing (Figure, Mark(..), Shape, Tone(..))


{-| One block of a stack, placed by its top left corner.
-}
block : Float -> Float -> Float -> String -> Shape
block x y w label =
    Figure.tile x y w 34 label
        |> Figure.mono
        |> Figure.tone Green
        |> Figure.solid


{-| One step of an evaluation, as a numbered token.
-}
bead : Float -> Float -> Int -> Shape
bead x y number =
    Figure.disc x y 9 (String.fromInt number)
        |> Figure.small
        |> Figure.solid
        |> Figure.tone Green


{-| An empty plate, centred on `x y`, where a line of code will go.
-}
hole : Float -> Float -> Float -> Shape
hole x y w =
    Figure.tile (x - w / 2) (y - 14) w 28 "?"
        |> Figure.mono
        |> Figure.ghost
        |> Figure.tone Grey


{-| The same plate with nothing in it, for a line that is still to come.
-}
blank : Float -> Float -> String -> Shape
blank left y source =
    Figure.tile left (y - 14) (Figure.chipWidth source) 28 ""
        |> Figure.ghost
        |> Figure.tone Grey


{-| Highlighter over `count` characters of a plate set with
`chipFrom left y`, starting at character `index`.

In a figure with steps, give every stroke of highlighter a `key`. A shape
without one fades in, and while it does the page draws it as a layer of its
own, so the highlighter stops letting the code show through.

-}
lit : Float -> Float -> Int -> Int -> Shape
lit left y index count =
    Figure.marker (left + 7 + toFloat index * 8.4) (y - 11) (toFloat count * 8.4 + 6) 22


nothing : Shape
nothing =
    Figure.group []


{-| The two sides of a claim, written large between two drawings.
-}
between : Float -> Float -> String -> Shape
between x y sign =
    Figure.code x y sign
        |> Figure.middle
        |> Figure.bold
        |> Figure.large



-- A RUN, WRITTEN DOWN


{-| One line of a run. `part` is what the next step works on, `steps` are the
numbers of the steps that led to this line, and `how` says what they did.
-}
type alias Rung =
    { source : String
    , part : String
    , steps : List Int
    , how : String
    }


{-| A run, each line under the line it came from. The first `shown` lines
are written out and the rest are blanks, still to come. The last line written
has its `part` marked, and turns green once the run is over.
-}
trail : { left : Float, top : Float, gap : Float } -> Int -> List Rung -> List Shape
trail place shown rungs =
    rungs
        |> List.indexedMap
            (\index rung ->
                let
                    y =
                        place.top + toFloat index * place.gap

                    last =
                        index == shown - 1

                    link =
                        if index == 0 then
                            nothing

                        else
                            taken place.left (y - place.gap + 18) (y - 18) (index < shown) rung
                in
                if index >= shown then
                    [ link, blank place.left y rung.source ]

                else if last && shown == List.length rungs then
                    [ link, Figure.chipFrom place.left y rung.source |> Figure.tone Green ]

                else if last then
                    [ link, Figure.chipFrom place.left y rung.source, Figure.highlight place.left y rung.source rung.part |> Figure.key "lit" ]

                else
                    [ link, Figure.chipFrom place.left y rung.source ]
            )
        |> List.concat


{-| The arrow into a line, with a token for each step it stands for. Until
the steps are taken the arrow is dashed and the tokens are empty.
-}
taken : Float -> Float -> Float -> Bool -> Rung -> Shape
taken left from to done rung =
    let
        x =
            left + 24

        halfway =
            (from + to) / 2

        tokens =
            List.indexedMap (\index number -> bead (x + 26 + toFloat index * 22) halfway number) rung.steps
    in
    if done then
        Figure.group
            (List.concat
                [ [ Figure.arrow ( x, from ) ( x, to ) ]
                , tokens
                , [ Figure.words (x + 21 + toFloat (List.length rung.steps) * 22) halfway rung.how
                        |> Figure.small
                        |> Figure.tone Grey
                  ]
                ]
            )

    else
        Figure.group
            ((Figure.arrow ( x, from ) ( x, to ) |> Figure.dashed |> Figure.tone Grey)
                :: List.map (Figure.ghost >> Figure.tone Grey) tokens
            )


{-| A block carried from one place to another by a function.
-}
move : ( Float, Float ) -> ( Float, Float ) -> String -> Shape
move from to name =
    Figure.arrow from to
        |> Figure.bend 14
        |> Figure.labelled name
        |> Figure.mono
        |> Figure.tone Green


{-| The same block carried back along the same curve.
-}
back : ( Float, Float ) -> ( Float, Float ) -> String -> Shape
back from to name =
    Figure.arrow from to
        |> Figure.bend -14
        |> Figure.labelled name
        |> Figure.mono
        |> Figure.tone Green


{-| Where a `case` looks: an arrow at the thing, and a remark over its tail.
-}
looks : Float -> Float -> Float -> String -> Shape
looks from to y remark =
    Figure.group
        [ Figure.arrow ( from, y ) ( to, y )
        , Figure.note from (y - 22) remark
        ]


runByHand : Figure
runByHand =
    let
        lines shown =
            trail { left = 30, top = 42, gap = 66 }
                shown
                [ Rung "Stack.pop (Stack.push 7 Empty)" "Stack.push 7 Empty" [] ""
                , Rung "Stack.pop (Push 7 Empty)" "Stack.pop (Push 7 Empty)" [ 1 ] "the body of push"
                , Rung "case Push 7 Empty of ..." "Push 7 Empty" [ 2 ] "the body of pop"
                , Rung "Just ( 7, Empty )" "" [ 3 ] "the branch that matches"
                ]

        pile =
            { x = 560, base = 170, width = 100 }

        plate =
            Figure.stack pile []

        loose =
            block 392 58 100 "7" |> Figure.key "top"

        placed =
            block pile.x (pile.base - 38) pile.width "Push 7" |> Figure.key "top"

        named lower =
            [ Figure.over 392 492 48 "x" |> Figure.mono |> Figure.bold
            , Figure.under 550 670 (pile.base + 34) lower |> Figure.mono |> Figure.bold
            ]
    in
    Figure.steps "run-by-hand"
        276
        { alt = "Four lines of code, each rewritten into the next: Stack.pop (Stack.push 7 Empty), Stack.pop (Push 7 Empty), a case on Push 7 Empty, and Just ( 7, Empty ). Beside them a block 7 is put on the plate Empty and taken off again."
        , caption = "Three steps, and each one swaps a piece of code for an equal piece. So every line is the same value, written another way."
        }
        [ ( "Start inside the brackets: a call to `push`, with `7` for `x` and `Empty` for `s`."
          , lines 1 ++ [ plate, loose ] ++ named "s"
          )
        , ( "Step 1 replaces the call by the body of `push`. The value is now a stack: one block on the plate."
          , lines 2 ++ [ plate, placed, move ( 496, 76 ) ( 604, 126 ) "push" ]
          )
        , ( "Step 2 replaces the call to `pop` by its body, a `case` that looks at the top of the stack."
          , lines 3 ++ [ plate, placed, looks 404 554 149 "pop looks here" ]
          )
        , ( "Step 3 takes the branch that matches a `Push` on top, with `7` for `x` and `Empty` for `rest`. Nothing is left to run."
          , lines 4 ++ [ plate, loose, back ( 604, 126 ) ( 498, 78 ) "pop" ] ++ named "rest"
          )
        ]



-- BOTH SIDES OF A CLAIM


{-| A claim with its two sides at the top, the run of each side under it, and
between the two runs the reason that drives them. `paid` is how many of the
three steps of the left side get taken.
-}
contest : { right : String, reason : String, paid : Int } -> List Shape
contest about =
    [ Figure.over 77 622 44 "equal" |> Figure.mono |> Figure.bold
    , Figure.chip 230 72 "Empty |> Stack.push 7 |> Stack.pop"
    , Figure.chip 540 72 about.right
    , if about.paid == 3 then
        Figure.arrow ( 230, 90 ) ( 230, 168 )

      else
        Figure.arrow ( 230, 90 ) ( 230, 168 ) |> Figure.dashed |> Figure.tone Grey
    , if about.paid > 0 then
        Figure.arrow ( 540, 90 ) ( 540, 168 )

      else
        Figure.arrow ( 540, 90 ) ( 540, 168 ) |> Figure.dashed |> Figure.tone Grey
    , Figure.words 552 129 "nothing to run" |> Figure.small |> Figure.tone Grey
    , Figure.chip 420 129 about.reason |> Figure.tone Green
    ]
        ++ List.map
            (\number ->
                if number > about.paid then
                    bead (230 + toFloat number * 22) 129 number |> Figure.ghost |> Figure.tone Grey

                else
                    bead (230 + toFloat number * 22) 129 number
            )
            [ 1, 2, 3 ]


{-| What a side has come down to.
-}
landed : Float -> String -> Shape
landed x source =
    Figure.chip x 186 source


{-| The verdict under the two results.
-}
verdict : Tone -> Mark -> String -> List Shape
verdict colour sign label =
    [ Figure.under 148 622 212 label |> Figure.tone colour
    , Figure.mark sign (385 - toFloat (String.length label) * 4 - 20) 228
    ]


bothSides : Figure
bothSides =
    let
        result =
            "Just ( 7, Empty )"
    in
    Figure.steps "both-sides"
        258
        { alt = "The two sides of a claim next to each other. An arrow marked with three steps takes the left side down to Just ( 7, Empty ). The right side is Just ( 7, Empty ) already. The two results are identical."
        , caption = "`refl` is the shortest reason there is: both sides come down to one and the same expression."
        }
        [ ( "The claim says its two sides are equal. `refl` is the reason: run both sides and compare what is left."
          , contest { right = result, reason = "refl", paid = 0 }
                ++ [ hole 230 186 163, hole 540 186 163 ]
          )
        , ( "The left side takes the three steps you did by hand. The right side has nothing left to run."
          , contest { right = result, reason = "refl", paid = 3 }
                ++ [ landed 230 result, landed 540 result ]
          )
        , ( "What is left is the same on both sides, and everything equals itself. The prover accepts: **Verified**."
          , contest { right = result, reason = "refl", paid = 3 }
                ++ [ landed 230 result |> Figure.tone Green
                   , landed 540 result |> Figure.tone Green
                   , between 385 186 "=="
                   ]
                ++ verdict Green Check "identical"
          )
        ]


threeAttempts : Figure
threeAttempts =
    let
        seven =
            "Just ( 7, Empty )"

        eight =
            "Just ( 8, Empty )"
    in
    Figure.steps "three-attempts"
        258
        { alt = "The same claim three times. With 8 on the right the two results differ in one place. With compute 3 all three steps are taken and the results are identical. With compute 2 the third step is never taken and the left side has no result."
        , caption = "The three attempts. `refl` runs as far as it takes. `compute n` is the same reason with a meter: `n` steps on each side and no more."
        }
        [ ( "`wrongTop` says `8` on the right. Both sides still run, the normal forms differ, and the prover prints the two of them."
          , contest { right = eight, reason = "refl", paid = 3 }
                ++ [ landed 230 seven
                   , landed 540 eight
                   , lit 148.6 186 7 1 |> Figure.key "lit left"
                   , lit 458.6 186 7 1 |> Figure.key "lit right"
                   , between 385 186 "/=" |> Figure.tone Red
                   ]
                ++ verdict Red Cross "normal forms differ"
          )
        , ( "`threeSteps` allows three steps on each side with `compute 3`. That is exactly what the left side needs."
          , contest { right = seven, reason = "compute 3", paid = 3 }
                ++ [ landed 230 seven |> Figure.tone Green
                   , landed 540 seven |> Figure.tone Green
                   , between 385 186 "=="
                   ]
                ++ verdict Green Check "identical"
          )
        , ( "`twoSteps` allows two with `compute 2`. The meter runs out before the left side is done, and the prover gives up."
          , contest { right = seven, reason = "compute 2", paid = 2 }
                ++ [ hole 230 186 163, landed 540 seven ]
                ++ verdict Red Cross "out of steps"
          )
        ]



-- UNKNOWNS


runWithNames : Figure
runWithNames =
    let
        lines shown part =
            trail { left = 30, top = 46, gap = 80 }
                shown
                [ Rung "Stack.pop (Stack.push x s)" "Stack.push x s" [] ""
                , Rung "Stack.pop (Push x s)" part [ 1 ] "the body of push"
                , Rung "Just ( x, s )" "" [ 2, 3 ] "the body of pop, then its branch"
                ]

        pile =
            Figure.someStack { x = 560, base = 206, width = 100, height = 84 } "s"

        loose =
            block 392 48 100 "x" |> Figure.key "top"

        placed =
            block 560 84 100 "Push x" |> Figure.key "top"
    in
    Figure.steps "run-with-names"
        240
        { alt = "The same run with names for the values. A block named x is put on a dashed column named s. The function pop looks only at the block on top, then takes it off again, and the result is Just ( x, s )."
        , caption = "The run never opens `x` or `s`. So what it ends in holds for every element and every stack."
        }
        [ ( "The same run, with `x` for `7` and `s` for `Empty`. Dashed means nobody knows what is inside."
          , lines 1 "" ++ [ pile, loose ]
          )
        , ( "`push` never looks at its arguments, so step 1 goes exactly as before."
          , lines 2 "Stack.pop (Push x s)" ++ [ pile, placed, move ( 496, 60 ) ( 604, 78 ) "push" ]
          )
        , ( "`pop` looks at the top and nowhere else. That is a `Push`, whatever `x` and `s` turn out to be."
          , lines 2 "Push" ++ [ pile, placed, looks 404 554 101 "pop looks here" ]
          )
        , ( "So the last two steps go through as well. Not one step asked what `x` or `s` were."
          , lines 3 "" ++ [ pile, loose, back ( 604, 78 ) ( 498, 62 ) "pop" ]
          )
        ]



-- A CASE IS A FORK


{-| One branch of `append`: its pattern, and what it gives.
-}
branch : Float -> Tone -> String -> String -> List Shape
branch y colour pattern result =
    let
        to =
            290 + Figure.chipWidth pattern
    in
    [ Figure.chipFrom 290 y pattern |> Figure.tone colour
    , Figure.arrow ( to + 4, y ) ( to + 36, y ) |> Figure.tone colour
    , Figure.chipFrom (to + 40) y result |> Figure.tone colour
    ]


noBranch : Figure
noBranch =
    let
        call source argument =
            [ Figure.chipFrom 30 40 source
            , Figure.highlight 30 40 source argument |> Figure.key "lit"
            , Figure.note (44 + Figure.chipWidth source) 40 "append looks at its first argument"
            ]

        road y colour =
            Figure.arrow ( 242, 152 ) ( 286, y ) |> Figure.tone colour
    in
    Figure.steps "no-branch"
        232
        { alt = "The case inside append drawn as a fork with two roads, one to the pattern Empty and one to the pattern Push x rest. When the first argument is the plate Empty, the first road is taken. When it is a dashed column named s, neither road can be taken."
        , caption = "A `case` can only choose when it sees a constructor. Faced with an unknown it waits. That is all stuck means: not false, only not finished."
        }
        [ ( "`Stack.append Empty s`: the first argument is `Empty`, so `append` takes its first branch and the result is `s`."
          , call "Stack.append Empty s" "Empty"
                ++ [ Figure.arrow ( 170, 58 ) ( 170, 134 )
                   , Figure.stack { x = 110, base = 141, width = 100 } []
                   , road 112 Green
                   , road 192 Grey |> Figure.dashed
                   ]
                ++ branch 108 Green "Empty" "b"
                ++ branch 196 Grey "Push x rest" "Push x (append rest b)"
                ++ [ Figure.arrow ( 424, 108 ) ( 500, 108 ) |> Figure.labelled "with s for b" |> Figure.tone Green
                   , Figure.chipFrom 504 108 "s" |> Figure.tone Green
                   , Figure.mark Check 554 108
                   ]
          )
        , ( "`Stack.append s Empty`: now the first argument is `s`, which could be either. No branch can be chosen, so evaluation is stuck."
          , call "Stack.append s Empty" "s"
                ++ [ Figure.arrow ( 153, 58 ) ( 153, 104 )
                   , Figure.someStack { x = 110, base = 194, width = 100, height = 84 } "s"
                   , road 112 Grey |> Figure.dashed
                   , road 192 Grey |> Figure.dashed
                   , Figure.mark Query 228 152
                   ]
                ++ branch 108 Grey "Empty" "b"
                ++ branch 196 Grey "Push x rest" "Push x (append rest b)"
                ++ [ Figure.note 304 152 "could be either" |> Figure.tone Red ]
          )
        ]


readInwards : Figure
readInwards =
    let
        kept =
            "Stack.append s Empty"

        opened =
            "(case s of ...)"

        column x heading wrote printed index =
            [ Figure.words x 26 heading |> Figure.middle |> Figure.small |> Figure.tone Grey
            , Figure.chip x 52 wrote
            , Figure.arrow ( x, 70 ) ( x, 104 )
            , Figure.chip x 122 printed |> Figure.tone Red
            , lit (x - Figure.chipWidth printed / 2) 122 index 1
            ]
    in
    Figure.still "read-inwards"
        236
        { alt = "Two expressions and how the prover prints them when they are stuck. Stack.append s Empty stays as it is. The call s |> Stack.pop is printed as a case on s with the branches left out. In both, the innermost name is s, and arrows lead from it to a dashed column named s."
        , caption = "Two ways a stuck spot is printed. In both, read inwards to the innermost name: that is the unknown the evaluation is waiting for."
        }
        (column 190 "a recursive function" kept kept 13
            ++ column 530 "any other function" "s |> Stack.pop" opened 6
            ++ [ Figure.words 360 87 "is printed as" |> Figure.middle |> Figure.small |> Figure.tone Grey
               , Figure.someStack { x = 310, base = 216, width = 100, height = 56 } "s"
               , Figure.arrow ( 219, 140 ) ( 304, 186 ) |> Figure.bend -10
               , Figure.arrow ( 522, 140 ) ( 416, 186 ) |> Figure.bend 10
               , Figure.note 432 204 "everything waits for this"
               ]
        )



-- CASE ANALYSIS


bothBranches : Figure
bothBranches =
    let
        goal =
            "not (not b) == b"

        left =
            360 - Figure.chipWidth goal / 2

        top =
            [ Figure.chip 360 42 goal
            , lit left 42 9 1 |> Figure.key "lit first"
            , lit left 42 15 1 |> Figure.key "lit second"
            ]

        head x name known =
            if known then
                Figure.tile (x - 42) 88 84 30 name |> Figure.mono |> Figure.pill |> Figure.tone Green |> Figure.solid

            else
                Figure.tile (x - 42) 88 84 30 name |> Figure.mono |> Figure.pill |> Figure.tone Grey |> Figure.ghost

        road x known =
            if known then
                Figure.arrow ( 360 + (x - 360) * 0.12, 62 ) ( x + (360 - x) * 0.28, 96 ) |> Figure.tone Green

            else
                Figure.arrow ( 360 + (x - 360) * 0.12, 62 ) ( x + (360 - x) * 0.28, 96 ) |> Figure.tone Grey |> Figure.dashed

        proved x value done =
            let
                reads =
                    "not (not " ++ value ++ ") == " ++ value

                ends =
                    value ++ " == " ++ value
            in
            if done then
                [ Figure.arrow ( x, 124 ) ( x, 146 )
                , Figure.chip x 164 reads
                , Figure.arrow ( x, 182 ) ( x, 212 ) |> Figure.labelled "refl" |> Figure.mono
                , Figure.chip x 230 ends |> Figure.tone Green
                , Figure.mark Check (x + Figure.chipWidth ends / 2 + 22) 230
                ]

            else
                [ Figure.arrow ( x, 124 ) ( x, 146 ) |> Figure.dashed |> Figure.tone Grey
                , hole x 164 (Figure.chipWidth reads)
                , Figure.arrow ( x, 182 ) ( x, 212 ) |> Figure.dashed |> Figure.tone Grey
                , hole x 230 (Figure.chipWidth ends)
                ]
    in
    Figure.steps "both-branches"
        302
        { alt = "The claim not (not b) == b at the top, with b unknown. Two roads lead down from it, one for True and one for False. On each road the claim is written out with that value, runs down to True == True or False == False, and gets a tick."
        , caption = "Case analysis: one stuck question becomes one small proof for each constructor. The goal is the same as before. Only the reason changed."
        }
        [ ( "`b` is unknown, so `not b` is stuck. But a `Bool` is `True` or `False`, and there is nothing else it can be."
          , top
                ++ [ road 190 False
                   , road 530 False
                   , Figure.mark Query 360 80
                   , head 190 "True" False
                   , head 530 "False" False
                   ]
                ++ proved 190 "True" False
                ++ proved 530 "False" False
          )
        , ( "In the `True` branch the prover knows what `b` is. The claim there is plain evaluation, so `refl` proves it."
          , top
                ++ [ road 190 True
                   , road 530 False
                   , head 190 "True" True
                   , head 530 "False" False
                   ]
                ++ proved 190 "True" True
                ++ proved 530 "False" False
          )
        , ( "The `False` branch goes the same way. Every constructor is covered, so the claim holds for every `b`."
          , top
                ++ [ road 190 True
                   , road 530 True
                   , head 190 "True" True
                   , head 530 "False" True
                   ]
                ++ proved 190 "True" True
                ++ proved 530 "False" True
                ++ [ Figure.under 83 645 258 "every constructor of Bool" |> Figure.tone Green ]
          )
        ]



-- REUSING A PROOF


findReplace : Figure
findReplace =
    let
        goal =
            "not (not (not b)) == not b"

        found =
            "not (not b)"

        remains =
            "not b == not b"

        scene =
            [ Figure.chipFrom 40 46 goal
            , Figure.arrow ( 64, 64 ) ( 64, 150 ) |> Figure.labelled "rewrite (notTwice b)" |> Figure.mono
            , Figure.arrow ( 426, 107 ) ( 254, 107 ) |> Figure.tone Green
            , Figure.tile 430 69 260 76 "" |> Figure.tone Green
            , Figure.code 446 89 "notTwice b" |> Figure.bold |> Figure.tone Green
            , Figure.words 652 89 "proved" |> Figure.end |> Figure.small |> Figure.tone Green
            , Figure.mark Check 670 89 |> Figure.small
            , Figure.chipFrom 446 121 found
            , Figure.code 570 121 "=="
            , Figure.chipFrom 598 121 "b"
            ]
    in
    Figure.steps "find-replace"
        206
        { alt = "A goal, not (not (not b)) == not b, and beside it a card with the proved fact not (not b) == b. The left side of the fact is found inside the goal and its right side is put there, which leaves not b == not b. Then refl finishes."
        , caption = "`rewrite fact reason` is find and replace with a fact you proved. The reason you give after it only has to deal with what is left."
        }
        [ ( "A goal to prove, and a fact that is proved already: `notTwice b` hands you `not (not b) == b`."
          , scene ++ [ blank 40 168 remains ]
          )
        , ( "`rewrite` looks for the left side of the fact inside the goal, and finds it."
          , scene
                ++ [ blank 40 168 remains
                   , Figure.highlight 40 46 goal found |> Figure.key "lit goal"
                   , Figure.highlight 446 121 found found |> Figure.key "lit fact"
                   ]
          )
        , ( "It puts the right side of the fact there. What is left to prove is `not b == not b`."
          , scene
                ++ [ Figure.chipFrom 40 168 remains
                   , Figure.highlight 40 168 remains "b" |> Figure.key "lit goal"
                   , Figure.highlight 598 121 "b" "b" |> Figure.key "lit fact"
                   ]
          )
        , ( "Both sides are identical now, so `refl` finishes the proof."
          , scene
                ++ [ Figure.chipFrom 40 168 remains |> Figure.tone Green
                   , Figure.arrow ( 184, 168 ) ( 246, 168 ) |> Figure.labelled "refl" |> Figure.mono
                   , Figure.mark Check 270 168 |> Figure.large
                   , Figure.words 298 168 "nothing left to prove"
                   ]
          )
        ]



-- INDUCTION


oneBlockLower : Figure
oneBlockLower =
    let
        unknown x label =
            Figure.group
                [ Figure.someStack { x = x, base = 236, width = 160, height = 96 } ""
                , Figure.code (x + 80) 190 label |> Figure.middle |> Figure.bold
                ]

        top x =
            block x 102 160 "Push x"

        goal source part =
            [ Figure.chip 360 40 source
            , Figure.highlight (360 - Figure.chipWidth source / 2) 40 source part |> Figure.key "lit"
            ]

        sides lower =
            [ unknown 150 lower
            , top 150
            , between 370 170 "=="
            , unknown 430 "rest"
            , top 430
            ]
    in
    Figure.steps "one-block-lower"
        296
        { alt = "The two sides of the goal drawn as stacks. Each has the same block Push x on top. Under it the left side still has the call Stack.append rest Empty, and the right side has rest. Showing those two equal is the claim itself, for the smaller stack rest."
        , caption = "The `Push` branch does not finish the proof. It hands the same question down one block, to a stack that is smaller."
        }
        [ ( "In the `Push` branch the prover knows the top of `s`: a block `Push x` on some smaller stack `rest`."
          , goal "Stack.append s Empty == s" ""
                ++ [ Figure.chip 230 170 "Stack.append s Empty"
                   , between 370 170 "=="
                   , unknown 430 "rest"
                   , top 430
                   , Figure.under 430 590 250 "s" |> Figure.mono |> Figure.bold
                   ]
          )
        , ( "Now `append` can take one step: it keeps the block and moves on to `rest`. There it is stuck again."
          , goal "Push x (Stack.append rest Empty) == Push x rest" "Stack.append rest Empty"
                ++ sides "Stack.append\nrest Empty"
                ++ [ Figure.under 150 310 250 "stuck here" |> Figure.tone Red ]
          )
        , ( "What is left to show is the claim itself, for `rest`. The prover offers exactly that as a hypothesis."
          , goal "Push x (Stack.append rest Empty) == Push x rest" "Stack.append rest Empty"
                ++ sides "Stack.append\nrest Empty"
                ++ [ Figure.under 150 590 250 "Stack.append rest Empty == rest" |> Figure.mono |> Figure.bold |> Figure.tone Green ]
          )
        , ( "`rewrite (appendEmpty rest)` puts `rest` there. Both sides are now identical, and `refl` finishes."
          , (goal "Push x rest == Push x rest" "" |> List.map (Figure.tone Green))
                ++ sides "rest"
                ++ [ Figure.under 150 590 250 "identical" |> Figure.tone Green
                   , Figure.mark Check 322 266
                   ]
          )
        ]


leansOn : Figure
leansOn =
    let
        base =
            190

        piles =
            [ ( 96, [ "Push 4", "Push 2", "Push 7" ] )
            , ( 252, [ "Push 2", "Push 7" ] )
            , ( 408, [ "Push 7" ] )
            , ( 564, [] )
            ]

        stacks =
            piles
                |> List.map
                    (\( x, blocks ) ->
                        Figure.stack { x = x, base = base, width = 90 } (List.map (\label -> ( label, Green )) blocks)
                    )

        signs proved =
            piles
                |> List.indexedMap
                    (\index ( x, blocks ) ->
                        Figure.mark
                            (if index >= List.length piles - proved then
                                Check

                             else
                                Query
                            )
                            (x + 45)
                            (base - toFloat (List.length blocks) * 38 - 18)
                    )

        leans count =
            piles
                |> List.take count
                |> List.map
                    (\( x, blocks ) ->
                        let
                            y =
                                base - toFloat (List.length blocks) * 38 - 18
                        in
                        Figure.arrow ( x + 62, y - 3 ) ( x + 184, y + 31 )
                            |> Figure.bend 12
                            |> Figure.labelled "leans on"
                            |> Figure.small
                    )

        rest =
            [ Figure.line [ ( 92, 116 ), ( 86, 116 ), ( 86, 184 ), ( 92, 184 ) ]
            , Figure.code 78 150 "rest" |> Figure.end |> Figure.bold
            ]

        byRunning =
            Figure.code 630 (base - 18) "refl" |> Figure.tone Green
    in
    Figure.steps "leans-on"
        236
        { alt = "Four stacks in a row, of three blocks, two blocks, one block and none. Each is the one before it without its top block. An arrow leads from each stack to the next smaller one, and the last arrow ends at the empty stack, which is proved by refl."
        , caption = "A proof by induction leans on the same claim for a smaller stack. The chain always ends at `Empty`, so it is never a circle."
        }
        [ ( "The proof for a stack of three leans on the claim for `rest`: the two blocks under the top one."
          , stacks ++ signs 0 ++ leans 1 ++ rest
          )
        , ( "That one leans on a stack of one, and that on `Empty`. The `Empty` branch is plain `refl`. It leans on nothing."
          , stacks ++ signs 1 ++ leans 3 ++ rest ++ [ byRunning ]
          )
        , ( "So the chain ends, and every stack on it holds. `rest` is always smaller, so no proof ever leans on itself."
          , stacks ++ signs 4 ++ leans 3 ++ rest ++ [ byRunning ]
          )
        ]
