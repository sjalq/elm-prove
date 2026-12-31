module Course.Figures.ProvingMore exposing
    ( hypothesisCard
    , lawOnTheLine
    , notProvedMap
    , ruledOut
    , searchFindsProof
    , sizeAsASum
    , toolbox
    , twoHalves
    , yourMove
    )

{-| The pictures of the second half of branch two: number facts, claims that
were not proved, hypotheses, impossible cases, both halves, the search, and
the toolbox.
-}

import Course.Figure as Figure exposing (Figure, Mark(..), Shape, Tone(..))


{-| A fact you hold while proving: code on a green card.
-}
card : Float -> Float -> Float -> String -> Shape
card x y w source =
    Figure.tile x y w 28 source
        |> Figure.mono
        |> Figure.tone Green


{-| A move you write into a proof, such as a reason: a solid block of code
centred on `x y`. Ink for a move that stands, red for one the prover refuses.
Green stays free for the things a claim is about and for what holds.
-}
reason : Tone -> Float -> Float -> String -> Shape
reason colour x y word =
    let
        w =
            toFloat (String.length word) * 8.4 + 24
    in
    Figure.tile (x - w / 2) (y - 14) w 28 word
        |> Figure.mono
        |> Figure.tone colour
        |> Figure.solid


{-| The place of a reason nobody has given yet: a dashed block centred on
`x y`.
-}
hole : Float -> Float -> Float -> String -> Shape
hole x y w word =
    Figure.tile (x - w / 2) (y - 14) w 28 word
        |> Figure.mono
        |> Figure.ghost
        |> Figure.tone Grey


{-| A plate of code with highlighter on one part of it, set like
`Figure.chipFrom left y source`. The highlighter lies between the plate and
its code, so the code sits on top of it at full strength.
-}
marked : Float -> Float -> String -> String -> Shape
marked left y source part =
    let
        width =
            Figure.chipWidth source
    in
    Figure.group
        [ Figure.tile left (y - 14) width 28 ""
        , Figure.highlight left y source part
        , Figure.code (left + width / 2) y source |> Figure.middle
        ]


{-| A small grey word next to a part of the drawing.
-}
caption : Float -> Float -> String -> Shape
caption x y text =
    Figure.words x y text
        |> Figure.small
        |> Figure.tone Grey


{-| A hop that lands where it started: a loop that leaves the point `x y`
upwards and comes back down to it, with a head where it lands.
-}
loop : Float -> Float -> Shape
loop x y =
    let
        at dx dy =
            String.fromFloat (x + dx) ++ " " ++ String.fromFloat (y + dy)
    in
    Figure.group
        [ Figure.path ("M" ++ at 0 0 ++ " C" ++ at -44 -52 ++ " " ++ at 44 -52 ++ " " ++ at 5.5 -6.5)
            |> Figure.tone Green
        , Figure.path ("M" ++ at 0 0 ++ " L" ++ at 11.3 -4.9 ++ " L" ++ at 2.9 -12 ++ " Z")
            |> Figure.tone Green
            |> Figure.solid
        ]



-- NUMBER FACTS


lawOnTheLine : Figure
lawOnTheLine =
    let
        ground =
            156

        at k =
            360 + 80 * toFloat k

        numbers =
            List.range -3 3

        line =
            (Figure.arrow ( 40, ground ) ( 680, ground ) |> Figure.bothWays)
                :: List.concatMap
                    (\k ->
                        [ Figure.line [ ( at k, ground - 6 ), ( at k, ground + 6 ) ]
                        , Figure.code (at k) (ground + 22) (String.fromInt k) |> Figure.middle
                        ]
                    )
                    numbers

        adds x y =
            [ loop x y
            , Figure.code x (y - 54) "+ 0" |> Figure.middle |> Figure.bold |> Figure.tone Green
            ]

        token x y label =
            Figure.disc x y 15 label
                |> Figure.mono
                |> Figure.bold
                |> Figure.tone Green
                |> Figure.key "a"
    in
    Figure.steps "law-on-the-line"
        240
        { alt = "A number line from minus three to three. First the number 3 is tried: adding 0 lands on 3 again. Then a stands for any point of the line, and nothing can be run. Last, a hop that goes nowhere is drawn at every point, with one bracket under the whole line."
        , caption = "Evaluation settles what it can run. A law of the integers settles every number at once, and `omega` is the reason that says so."
        }
        [ ( "Put a number in for `a` and the claim can be run: `3 + 0` is `3`. That settles one point of the line."
          , line
                ++ adds (at 3) (ground - 41)
                ++ [ token (at 3) (ground - 24) "3" |> Figure.solid
                   , Figure.mark Check (at 3 + 36) (ground - 24)
                   , Figure.chipFrom 40 44 "3 + 0"
                   , Figure.arrow ( 110, 44 ) ( 146, 44 )
                   , Figure.chipFrom 154 44 "3"
                   , Figure.under (at 3 - 50) (at 3 + 50) (ground + 40) "one number"
                   ]
                ++ (numbers
                        |> List.filter (\k -> k /= 3)
                        |> List.map (\k -> Figure.mark Query (at k) (ground - 24) |> Figure.small)
                   )
          )
        , ( "The claim is about every `a`. With no number in hand there is nothing to run, and `compute` stops at once."
          , line
                ++ [ token (at 0) 90 "a" |> Figure.ghost
                   , Figure.arrow ( 120, 126 ) ( 600, 126 ) |> Figure.bothWays |> Figure.dashed |> Figure.tone Grey
                   , Figure.chipFrom 40 44 "a + 0"
                   , Figure.note 116 44 "nothing to run"
                   , Figure.under 60 660 (ground + 40) "a can be any integer" |> Figure.tone Grey
                   ]
          )
        , ( "`omega` needs no number. Adding `0` moves nothing, wherever it stands: a law of the integers, true of the whole line at once."
          , line
                ++ List.concatMap (\k -> adds (at k) (ground - 8)) numbers
                ++ [ Figure.chipFrom 40 44 "a + 0 == a"
                   , reason Ink 193 44 "omega"
                   , Figure.mark Check 245 44
                   , Figure.under 60 660 (ground + 40) "one law, every integer" |> Figure.tone Green
                   ]
          )
        ]


sizeAsASum : Figure
sizeAsASum =
    let
        pile =
            [ Figure.someStack { x = 150, base = 190, width = 110, height = 84 } "s"
            , Figure.tile 150 68 110 34 "Push x" |> Figure.mono |> Figure.tone Green |> Figure.solid
            ]

        brace top bottom =
            Figure.line [ ( 142, top ), ( 136, top ), ( 136, bottom ), ( 142, bottom ) ]

        counted =
            [ brace 70 100
            , Figure.code 124 85 "1" |> Figure.end
            , brace 108 188
            , Figure.code 124 148 "Stack.size s" |> Figure.end
            ]

        sides =
            [ caption 300 44 "left side"
            , caption 300 138 "right side"
            , Figure.code 310 107 "==" |> Figure.bold |> Figure.large
            ]

        unknown x y =
            Figure.tile x (y - 14) 126 28 "Stack.size s"
                |> Figure.mono
                |> Figure.pill
                |> Figure.ghost
                |> Figure.tone Grey
    in
    Figure.steps "size-as-a-sum"
        212
        { alt = "A block marked Push x on a dashed column named s, next to the two sides of a claim. The left side is evaluated until it reads 1 + Stack.size s. Then Stack.size s is drawn as one dashed token on both sides, and the two sides are the same sum."
        , caption = "`omega` evaluates what it can, treats what is left as an unknown integer, and lets the laws of the integers finish."
        }
        [ ( "The claim: push an element and the size goes up by one. `s` is unknown, so nobody can count it."
          , pile
                ++ sides
                ++ [ brace 70 188
                   , Figure.mark Query 112 129
                   , Figure.chipFrom 300 70 "s |> Stack.push x |> Stack.size"
                   , Figure.chipFrom 300 164 "Stack.size s + 1" |> Figure.key "right"
                   , Figure.mark Query 358 107
                   ]
          )
        , ( "`omega` evaluates first. `push` runs, `size` counts the block it can see, and then it is stuck on `s`."
          , pile
                ++ sides
                ++ counted
                ++ [ marked 300 70 "1 + Stack.size s" "Stack.size s"
                   , marked 300 164 "Stack.size s + 1" "Stack.size s" |> Figure.key "right"
                   , Figure.mark Query 358 107
                   , Figure.note 476 107 "the same stuck call\non both sides"
                   ]
          )
        , ( "It leaves `s` shut. `Stack.size s` is one unknown integer on both sides, and adding `1` before or after it is the same sum."
          , pile
                ++ sides
                ++ counted
                ++ [ Figure.code 310 70 "1 +"
                   , unknown 346 70
                   , unknown 300 164
                   , Figure.code 436 164 "+ 1"
                   , reason Ink 383 107 "omega"
                   , Figure.mark Check 435 107
                   , Figure.note 500 107 "one unknown integer,\nthe same sum"
                   ]
          )
        ]



-- UNPROVED IS NOT FALSE


notProvedMap : Figure
notProvedMap =
    let
        says y word colour =
            [ caption 30 (y - 10) "the prover says"
            , Figure.words 30 (y + 10) word |> Figure.bold |> Figure.tone colour
            ]

        rows =
            says 66 "Verified" Green ++ says 166 "not proved" Grey

        -- a claim by name, its statement on a plate with `part` marked, and a verdict
        judged cx y name source part kind =
            let
                width =
                    Figure.chipWidth source

                from =
                    cx - (width + 30) / 2
            in
            [ Figure.code (from + width / 2) (y - 26) name |> Figure.middle |> Figure.small |> Figure.tone Grey
            , if String.isEmpty part then
                Figure.chipFrom from y source

              else
                marked from y source part
            , Figure.mark kind (from + width + 19) y
            ]

        opposite =
            "(0 + 1 == 0) == False"

        breaks cx part =
            Figure.group (judged cx 74 "plusOneBreaks" opposite part Check)
                |> Figure.key "breaks"

        twice =
            judged 278 152 "twice" "a + a == 2 * a" "" Query

        plusOne kind =
            judged 554 152 "plusOne" "a + 1 == a" "" kind

        message cx text =
            Figure.code cx 196 text |> Figure.middle |> Figure.small |> Figure.tone Red

        cells =
            [ Figure.tile 142 30 272 72 "" |> Figure.tone Green
            , Figure.tile 418 30 272 72 "" |> Figure.ghost |> Figure.tone Grey
            , Figure.tile 142 108 272 116 "" |> Figure.tone Green
            , Figure.tile 418 108 272 116 "" |> Figure.tone Red
            , Figure.note 554 66 "always empty" |> Figure.middle
            , Figure.under 142 414 238 "the claim is true" |> Figure.tone Green
            , Figure.under 418 690 238 "the claim is false" |> Figure.tone Red
            ]

        missing =
            Figure.note 278 196 "true, but omega\ndoes not multiply" |> Figure.middle
    in
    Figure.steps "not-proved-map"
        282
        { alt = "A grid of claims. Its rows are what the prover says: Verified, or not proved. Its columns are what the claim is: true, or false. The claim that 0 + 1 == 0 is False sits at Verified and true. The corner for Verified and false is always empty. Not proved holds a + a == 2 * a on the true side and a + 1 == a on the false side, where the input 0 breaks it."
        , caption = "Everything Verified is true. Not proved is a mixed pile: some of it is false, and some of it is true with no proof found yet."
        }
        [ ( "Three claims, two kinds of answer. `twice` and `plusOne` land in the same pile, and their messages look alike."
          , [ Figure.tile 142 30 548 72 "" |> Figure.outline |> Figure.tone Green
            , Figure.tile 142 108 548 116 "" |> Figure.ghost |> Figure.tone Grey
            , breaks 416 ""
            ]
                ++ rows
                ++ twice
                ++ plusOne Query
                ++ [ message 278 "Linear normal forms differ:\n(a + a) /= (2 * a)"
                   , message 554 "Linear normal forms differ:\n(a + 1) /= a"
                   , Figure.under 142 690 238 "true or false? the answer does not say" |> Figure.tone Grey
                   ]
          )
        , ( "Sort them by what is the case. Nothing false is ever Verified, but not proved holds both: `twice` is true, `plusOne` is false."
          , cells
                ++ rows
                ++ (breaks 278 "" :: twice)
                ++ plusOne Query
                ++ [ missing
                   , Figure.note 554 196 "false, so no reason\ncan prove it" |> Figure.middle
                   ]
          )
        , ( "With `0` for `a`, `0 + 1` is not `0`. One input that breaks a claim is a counterexample, and that much the prover can verify."
          , cells
                ++ rows
                ++ (breaks 278 "0 + 1 == 0" :: twice)
                ++ plusOne Cross
                ++ [ missing
                   , Figure.disc 462 196 13 "0" |> Figure.mono |> Figure.bold |> Figure.tone Red |> Figure.solid
                   , Figure.arrow ( 471, 186 ) ( 498, 169 ) |> Figure.tone Red
                   , Figure.note 484 198 "counterexample" |> Figure.tone Red
                   , Figure.arrow ( 484, 144 ) ( 346, 93 )
                   ]
          )
        ]



-- USING A HYPOTHESIS


hypothesisCard : Figure
hypothesisCard =
    let
        fact =
            "isQueued op == True"

        fork =
            [ Figure.code 40 44 "safeStart op" |> Figure.small |> Figure.tone Grey
            , caption 134 44 "opens to"
            , Figure.code 40 110 "if" |> Figure.bold |> Figure.large
            , Figure.code 262 80 "then" |> Figure.small |> Figure.end
            , Figure.code 262 140 "else" |> Figure.small |> Figure.end
            , Figure.line [ ( 30, 204 ), ( 690, 204 ) ] |> Figure.dashed |> Figure.tone Grey
            , Figure.words 40 242 "Hypotheses" |> Figure.bold
            ]

        -- the other side of the claim, level with whatever it is compared to
        rightSide y colour =
            [ Figure.group
                [ caption 528 (y - 28) "right side"
                , Figure.chipFrom 528 y "startOperation op" |> Figure.tone colour
                ]
                |> Figure.key "right"
            , Figure.code 507 y "=="
                |> Figure.middle
                |> Figure.bold
                |> Figure.large
                |> Figure.tone colour
                |> Figure.key "equals"
            ]

        stuck =
            [ Figure.chipFrom 72 110 "isQueued op"
            , Figure.mark Query 204 110
            , Figure.arrow ( 224, 110 ) ( 318, 72 ) |> Figure.dashed |> Figure.tone Grey
            , Figure.arrow ( 224, 110 ) ( 318, 148 ) |> Figure.dashed |> Figure.tone Grey
            , Figure.chipFrom 324 72 "startOperation op"
            , Figure.chipFrom 324 148 "op"
            ]
                ++ rightSide 110 Ink

        held =
            [ card 146 228 176 fact
            , Figure.arrow ( 454, 242 ) ( 330, 242 )
            , Figure.chipFrom 462 242 "when (op |> isQueued)"
            ]
    in
    Figure.steps "hypothesis-card"
        276
        { alt = "The body of safeStart drawn as a fork: an if with a then branch leading to startOperation op and an else branch leading to op, to be compared with the right side, startOperation op. At first the fork cannot choose. Then a card reading isQueued op == True appears among the hypotheses, is used at the if, and the then branch is taken."
        , caption = "A condition narrows what the claim promises, and hands the proof a fact to use. Here that fact gets a stuck `if` moving."
        }
        [ ( "Open `safeStart op` and evaluation stops at the `if`. With `op` unknown, nobody can say whether it is queued."
          , fork
                ++ stuck
                ++ [ Figure.code 146 242 "(none)" |> Figure.tone Grey ]
          )
        , ( "`when (op |> isQueued)` makes the claim promise less. In return its condition is a fact you hold: a hypothesis."
          , fork
                ++ stuck
                ++ held
                ++ [ card 146 228 176 fact |> Figure.key "fact" ]
          )
        , ( "The prover uses the fact at the `if`: the test is `True`, the `then` branch is taken, and both sides agree."
          , fork
                ++ held
                ++ [ Figure.chipFrom 72 110 "isQueued op" |> Figure.tone Green
                   , Figure.mark Check 204 110
                   , Figure.arrow ( 224, 110 ) ( 318, 72 ) |> Figure.tone Green
                   , Figure.arrow ( 224, 110 ) ( 318, 148 ) |> Figure.dashed |> Figure.tone Grey
                   , Figure.chipFrom 324 72 "startOperation op" |> Figure.tone Green
                   , Figure.chipFrom 324 148 "op" |> Figure.ghost |> Figure.tone Grey
                   ]
                ++ rightSide 72 Green
                ++ [ Figure.mark Check 507 102
                   , card 40 132 176 fact |> Figure.key "fact"
                   ]
          )
        ]



-- IMPOSSIBLE CASES


ruledOut : Figure
ruledOut =
    let
        rows =
            [ ( 82, "Queued", False ), ( 126, "Running", False ), ( 170, "Finished", True ), ( 214, "Cancelled", True ) ]

        frame =
            [ Figure.code 50 40 "case st of" |> Figure.bold
            , caption 226 40 "hypothesis in that branch"
            , caption 530 40 "reason"
            , Figure.line [ ( 62, 54 ), ( 62, 214 ) ]
            ]
                ++ List.map (\( y, _, _ ) -> Figure.line [ ( 62, y ), ( 82, y ) ]) rows

        status y name terminal crossed =
            let
                token =
                    Figure.tile 86 (y - 17) 120 34 name
                        |> Figure.mono
                        |> Figure.pill
            in
            if crossed then
                [ token |> Figure.ghost |> Figure.tone Grey
                , Figure.line [ ( 96, y + 13 ), ( 196, y - 13 ) ] |> Figure.tone Red
                ]

            else if terminal then
                [ token |> Figure.tone Green |> Figure.solid ]

            else
                [ token |> Figure.tone Green ]

        holds y source colour =
            Figure.tile 226 (y - 15) 280 30 source
                |> Figure.mono
                |> Figure.tone colour

        -- one width for every reason, so that the column reads as a column
        given y word colour =
            Figure.tile 530 (y - 14) 104 28 word
                |> Figure.mono
                |> Figure.tone colour
                |> Figure.solid

        says kind message colour =
            [ caption 86 258 "the prover says"
            , Figure.mark kind 196 258 |> Figure.small
            , message |> Figure.tone colour
            ]

        table crossed written evaluated =
            frame
                ++ List.concatMap
                    (\( y, name, terminal ) ->
                        status y name terminal (crossed && not terminal)
                            ++ [ if not evaluated then
                                    holds y ("isTerminal " ++ name ++ " == True") Green

                                 else if terminal then
                                    holds y "True == True" Green

                                 else
                                    holds y "False == True" Red
                               ]
                            ++ (if terminal then
                                    written y

                                else if crossed then
                                    [ given y "impossible" Ink, Figure.mark Check 658 y ]

                                else
                                    [ hole 582 y 104 "todo" ]
                               )
                    )
                    rows

        proved y =
            [ given y "refl" Ink, Figure.mark Check 658 y ]

        unfinished =
            says Query (Figure.code 214 258 "Unfinished proof hole" |> Figure.small) Ink
    in
    Figure.steps "ruled-out-branches"
        286
        { alt = "A case analysis with four branches: Queued, Running, Finished and Cancelled. Each branch holds the hypothesis that its status is terminal. For Queued and Running that hypothesis evaluates to False == True, so the two branches are crossed out and closed with impossible. In Finished the hypothesis holds, and impossible is refused there."
        , caption = "A case analysis under a condition can have branches the condition rules out. `impossible` closes them, and the prover checks that the contradiction is real."
        }
        [ ( "Case analysis on `st` gives four branches. In each one `st` is known, so the hypothesis from `when` names that status."
          , table False proved False ++ unfinished
          )
        , ( "Evaluate the left side of each hypothesis. In `Queued` and `Running` it now says `False == True`, which can never hold."
          , table False proved True ++ unfinished
          )
        , ( "Hypotheses that cannot all be true are a contradiction: such a branch never happens, and `impossible` is the reason that closes it."
          , table True proved True
                ++ says Check (Figure.words 214 258 "Verified" |> Figure.bold) Green
          )
        , ( "It is no way to skip work. In `Finished` the hypothesis holds, the case is real, and the prover refuses `impossible`."
          , table True
                (\y ->
                    if y == 170 then
                        [ given y "impossible" Red, Figure.mark Cross 658 y ]

                    else
                        proved y
                )
                True
                ++ says Cross (Figure.code 214 258 "No contradiction found in local hypotheses" |> Figure.small) Red
          )
        ]



-- BOTH HALVES


twoHalves : Figure
twoHalves =
    let
        half name x source =
            Figure.tile x 64 280 52 source
                |> Figure.mono
                |> Figure.key name

        left x =
            half "left" x "s |> Stack.push x |> Stack.peek\n== Just x"

        popHalf =
            "s |> Stack.push x |> Stack.pop\n== Just ( x, s )"

        right x =
            half "right" x popHalf

        -- the right half with highlighter between the plate and its code
        shown x =
            Figure.group
                [ Figure.tile x 64 280 52 ""
                , Figure.marker (x + 10) 70 260 40
                , Figure.code (x + 140) 90 popHalf |> Figure.middle
                ]
                |> Figure.key "right"

        joint colour =
            Figure.code 360 90 "/\\" |> Figure.middle |> Figure.bold |> Figure.large |> Figure.tone colour

        given x word =
            [ Figure.arrow ( x, 176 ) ( x, 124 )
            , reason Ink x 192 word
            , Figure.mark Check (x + 48) 192
            ]

        written source =
            [ Figure.under 120 600 218 ""
            , Figure.code 360 238 source |> Figure.middle
            ]
    in
    Figure.steps "two-halves"
        266
        { alt = "A goal drawn as one plate holding two equalities joined by a wedge. One reason, refl, is refused. Then the plate comes apart into a left half and a right half, each with its own reason. Last, the right half gets todo, and it alone is what the hole shows."
        , caption = "A goal joined by `/\\` is two goals. `split first second` hands each half a reason of its own."
        }
        [ ( "`refl` closes one `==`. This goal is two of them joined by `/\\`, so `refl` cannot discharge it."
          , [ Figure.tile 30 52 660 76 "" |> Figure.tone Green
            , Figure.over 30 690 44 "one goal"
            , left 44
            , right 396
            , joint Ink
            , Figure.arrow ( 360, 176 ) ( 360, 136 )
            , reason Red 360 192 "refl"
            , Figure.mark Cross 408 192
            , Figure.code 360 230 "Cannot discharge non-equality goal by computation" |> Figure.middle |> Figure.small |> Figure.tone Red
            ]
          )
        , ( "`split` takes the goal apart at the `/\\`. Each half is now a goal of its own, with a reason of its own."
          , [ Figure.over 30 310 56 "left half"
            , Figure.over 410 690 56 "right half"
            , left 30
            , right 410
            , joint Grey
            ]
                ++ given 170 "refl"
                ++ given 550 "refl"
                ++ written "split refl refl"
          )
        , ( "Put `todo` second and the hole shows only the right half. The left half is already discharged."
          , [ Figure.over 30 310 56 "discharged" |> Figure.tone Green
            , Figure.over 410 690 56 "what the hole shows"
            , left 30 |> Figure.tone Green
            , shown 410
            , joint Grey
            ]
                ++ given 170 "refl"
                ++ [ Figure.arrow ( 550, 176 ) ( 550, 124 )
                   , hole 550 192 80 "todo"
                   ]
                ++ written "split refl todo"
          )
        ]



-- LETTING IT SEARCH


searchFindsProof : Figure
searchFindsProof =
    let
        moves =
            [ ( 1, "a contradiction", False )
            , ( 2, "evaluation", False )
            , ( 3, "omega", True )
            , ( 4, "the hypotheses", False )
            , ( 5, "take it apart", False )
            ]

        rowOf n =
            68 + 36 * toFloat (n - 1)

        number x y n colour =
            Figure.disc x y 11 (String.fromInt n)
                |> Figure.small
                |> Figure.tone colour

        list chosen =
            caption 30 36 "the moves, in order"
                :: List.concatMap
                    (\( n, name, isCode ) ->
                        let
                            tag =
                                Figure.tile 62 (rowOf n - 14) 150 28 name

                            styled =
                                if isCode then
                                    tag |> Figure.mono

                                else
                                    tag |> Figure.regular
                        in
                        [ number 42 (rowOf n) n Ink
                        , if n == 5 && chosen then
                            styled |> Figure.tone Green |> Figure.solid

                          else if n < 5 then
                            styled |> Figure.tone Grey

                          else
                            styled
                        ]
                            ++ (if n < 5 then
                                    [ Figure.mark Cross 232 (rowOf n) |> Figure.small ]

                                else
                                    []
                               )
                    )
                    moves

        root y =
            Figure.group
                [ Figure.chip 486 y "(st |> applyEvent ev |> isTerminal) == True"
                , card 388 (y + 22) 196 "isTerminal st == True"
                ]
                |> Figure.key "root"

        branches =
            [ ( 337, "Queued", False ), ( 439, "Running", False ), ( 541, "Finished", True ), ( 643, "Cancelled", True ) ]

        tree =
            [ Figure.line [ ( 486, 94 ), ( 486, 116 ) ]
            , Figure.line [ ( 337, 134 ), ( 337, 116 ), ( 643, 116 ), ( 643, 134 ) ]
            , Figure.line [ ( 439, 116 ), ( 439, 134 ) ]
            , Figure.line [ ( 541, 116 ), ( 541, 134 ) ]
            , number 486 116 5 Green |> Figure.solid
            ]
                ++ List.map
                    (\( x, name, terminal ) ->
                        let
                            token =
                                Figure.tile (x - 46) 138 92 34 name
                                    |> Figure.mono
                                    |> Figure.pill
                                    |> Figure.tone Green
                        in
                        if terminal then
                            token |> Figure.solid

                        else
                            token
                    )
                    branches

        closed =
            List.concatMap
                (\( x, _, terminal ) ->
                    [ Figure.mark Check (x + 38) 140 |> Figure.small
                    , number x
                        196
                        (if terminal then
                            2

                         else
                            1
                        )
                        Green
                        |> Figure.solid
                    , Figure.words x
                        220
                        (if terminal then
                            "evaluation"

                         else
                            "contradiction"
                        )
                        |> Figure.middle
                        |> Figure.small
                        |> Figure.bold
                        |> Figure.tone Green
                    ]
                )
                branches
    in
    Figure.steps "search-finds-proof"
        246
        { alt = "On the left a numbered list of five moves: a contradiction, evaluation, omega, the hypotheses, take it apart. On the right a goal with its hypothesis. The first four moves fail on it. The fifth opens four branches, Queued, Running, Finished and Cancelled, and each branch is then closed by move 1 or move 2."
        , caption = "The search runs the rhythm you know: try each move in turn, take the unknown apart when the others fail, and stop when every branch is closed."
        }
        [ ( "`auto` tries the moves you know, in a fixed order. On this goal the first four fail: evaluation, for one, is stuck on `st`."
          , list False
                ++ [ caption 300 76 "goal, and the hypothesis it comes with"
                   , root 102
                   , Figure.note 486 178 "stuck on st" |> Figure.middle
                   ]
          )
        , ( "The last move takes the stuck unknown apart: a case analysis on `st`. In each branch the list starts again from the top."
          , list True
                ++ (root 44 :: tree)
                ++ List.map (\( x, _, _ ) -> Figure.mark Query x 196 |> Figure.small) branches
          )
        , ( "`Queued` and `Running` close at move 1, a contradiction, `Finished` and `Cancelled` at move 2. No branch is left open: a complete proof."
          , list True ++ (root 44 :: tree) ++ closed
          )
        ]


yourMove : Figure
yourMove =
    let
        goal =
            Figure.chip 360 36 "Stack.append (Stack.append a b) c == Stack.append a (Stack.append b c)"

        column x name =
            Figure.someStack { x = x, base = 214, width = 78, height = 96 } name

        others =
            [ column 321 "b", column 437 "c" ]

        opened =
            [ reason Ink 186 80 "case a of"
            , Figure.note 246 80 "your move"
            , Figure.line [ ( 186, 94 ), ( 186, 104 ) ]
            , Figure.line [ ( 131, 186 ), ( 131, 104 ), ( 244, 104 ), ( 244, 113 ) ]
            , Figure.stack { x = 100, base = 192, width = 62 } []
            , Figure.someStack { x = 205, base = 214, width = 78, height = 58 } "rest"
            , Figure.tile 205 118 78 34 "Push x" |> Figure.mono |> Figure.tone Green |> Figure.solid
            ]

        wanted x =
            [ hole x 238 58 ""
            , Figure.mark Query (x + 46) 238 |> Figure.small
            ]

        given x =
            [ reason Ink x 238 "auto"
            , Figure.mark Check (x + 48) 238
            ]
    in
    Figure.steps "your-move"
        272
        { alt = "A goal about appending three unknown stacks a, b and c, drawn as three dashed columns. First auto is refused. Then the column a is opened into its two cases, an empty plate and a block on a smaller column named rest, each with an open slot for a reason. Last, auto fills both slots."
        , caption = "A search that gives up tells you the next move is yours. Make that move, and hand the rest back to `auto`."
        }
        [ ( "Here `auto` gives up. With one `append` inside another it does not find which stack to take apart."
          , goal
                :: column 205 "a"
                :: others
                ++ [ reason Red 271 80 "auto"
                   , Figure.mark Cross 319 80
                   , Figure.code 338 80 "Auto could not prove" |> Figure.small |> Figure.tone Red
                   , Figure.under 195 525 224 "which one to take apart?"
                   ]
          )
        , ( "You can tell: `append` does its `case` on its first argument, and that is `a`. This one step is yours."
          , goal
                :: others
                ++ opened
                ++ wanted 121
                ++ wanted 234
                ++ [ Figure.note 540 166 "b and c\nstay shut" ]
          )
        , ( "Give `auto` as the reason in both branches. The rest is routine, and it finds it."
          , goal
                :: others
                ++ opened
                ++ given 121
                ++ given 234
                ++ [ Figure.seal 606 158 30
                   , Figure.mark Check 606 158 |> Figure.large
                   , Figure.words 606 204 "Verified" |> Figure.middle |> Figure.bold |> Figure.tone Green
                   ]
          )
        ]



-- PROVE A NEW CLAIM


toolbox : Figure
toolbox =
    let
        rowOf n =
            36 + 30 * toFloat (n - 1)

        row n tool cue art =
            let
                y =
                    rowOf n
            in
            [ Figure.disc 42 y 10 (String.fromInt n) |> Figure.small
            , Figure.tile 62 (y - 12) 118 24 tool |> Figure.mono |> Figure.solid
            , Figure.words 196 y cue
            ]
                ++ art y

        plate x y w colour =
            Figure.tile x (y - 10) w 20 "" |> Figure.tone colour

        word x y w source =
            Figure.tile x (y - 10) w 20 source |> Figure.mono |> Figure.small
    in
    Figure.still "toolbox-in-order"
        316
        { alt = "The steps of the lesson as a numbered column of eight blocks: todo, refl, when, case, rewrite, omega, impossible and split. Next to each is a cue of a few words and a small drawing. Under a dashed line a ninth block, auto, is marked as a shortcut."
        , caption = "The toolbox, in the order to reach for it. Each row is a cue to look for, and the move that answers it."
        }
        (row 1
            "todo"
            "State it, read the goal back"
            (\y ->
                [ Figure.tile 536 (y - 10) 56 20 "" |> Figure.ghost |> Figure.tone Grey
                , Figure.arrow ( 598, y ) ( 620, y )
                , word 624 y 60 "Goal"
                ]
            )
            ++ row 2
                "refl"
                "Try evaluation first"
                (\y ->
                    [ word 526 y 56 "Just x"
                    , Figure.code 596 y "==" |> Figure.middle |> Figure.small |> Figure.bold
                    , word 610 y 56 "Just x"
                    , Figure.mark Check 680 y |> Figure.small
                    ]
                )
            ++ row 3
                "when"
                "False as stated? Add a condition"
                (\y ->
                    [ Figure.mark Cross 548 y |> Figure.small
                    , Figure.tile 572 (y - 12) 106 24 "" |> Figure.ghost |> Figure.tone Blue
                    , Figure.mark Check 625 y |> Figure.small
                    ]
                )
            ++ row 4
                "case ... of"
                "Stuck on an unknown"
                (\y ->
                    [ word 530 y 28 "s" |> Figure.ghost |> Figure.tone Grey
                    , Figure.arrow ( 562, y ) ( 582, y )
                    , word 586 y 48 "Empty" |> Figure.tone Grey
                    , word 640 y 44 "Push" |> Figure.tone Green |> Figure.solid
                    ]
                )
            ++ row 5
                "rewrite"
                "Stuck where you hold a fact"
                (\y ->
                    [ plate 536 y 50 Green
                    , Figure.arrow ( 590, y ) ( 612, y )
                    , Figure.tile 616 (y - 10) 68 20 ""
                    , Figure.marker 624 (y - 6) 30 12
                    ]
                )
            ++ row 6
                "omega"
                "Left with numbers"
                (\y ->
                    Figure.line [ ( 534, y + 6 ), ( 686, y + 6 ) ]
                        :: (Figure.arrow ( 576, y + 3 ) ( 644, y + 3 ) |> Figure.bend 9 |> Figure.tone Green)
                        :: List.map (\x -> Figure.line [ ( x, y + 2 ), ( x, y + 10 ) ]) [ 542, 576, 610, 644, 678 ]
                )
            ++ row 7
                "impossible"
                "A branch the condition rules out"
                (\y ->
                    [ Figure.tile 562 (y - 10) 96 20 "" |> Figure.pill |> Figure.ghost |> Figure.tone Grey
                    , Figure.line [ ( 570, y + 9 ), ( 650, y - 9 ) ] |> Figure.tone Red
                    ]
                )
            ++ row 8
                "split"
                "Two facts in one claim"
                (\y ->
                    [ plate 536 y 62 Ink
                    , Figure.code 610 y "/\\" |> Figure.middle |> Figure.small |> Figure.bold
                    , plate 622 y 62 Ink
                    ]
                )
            ++ [ Figure.line [ ( 30, 264 ), ( 690, 264 ) ] |> Figure.dashed |> Figure.tone Grey
               , Figure.tile 62 272 118 24 "auto" |> Figure.mono |> Figure.outline
               , Figure.words 196 284 "A shortcut through this list"
               , Figure.arrow ( 540, 290 ) ( 682, 290 ) |> Figure.bend 9 |> Figure.dashed |> Figure.tone Green
               , Figure.disc 576 290 3 "" |> Figure.tone Grey |> Figure.solid
               , Figure.disc 610 290 3 "" |> Figure.tone Grey |> Figure.solid
               , Figure.disc 644 290 3 "" |> Figure.tone Grey |> Figure.solid
               ]
        )
