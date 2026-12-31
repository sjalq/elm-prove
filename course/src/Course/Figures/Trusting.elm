module Course.Figures.Trusting exposing (assumptionCrosses, certificateUnpacked, findOrCheck, fourChecks, gluedSteps, noOtherRoad, ruleBar, sixStages, theoremRoom, trustedModules, whatOkStandsOn)

{-| The pictures of branch four.
-}

import Course.Figure as Figure exposing (Figure, Mark(..), Shape, Tone(..))



-- FINDING VS CHECKING


{-| A maze of fifteen cells by five, with a door in the left wall and a way
out in the right wall, both in the middle row. A wall is the grid line it
lies on and the cells it runs between. `way` is the one way through, `tried`
is every dead end a search ran into before it found that way, as the cells it
walked, and `shortcut` is where a wrong way steps through a wall: after this
many cells of the right way, into the cell that many further on.
-}
maze :
    { across : List ( Int, Int, Int )
    , down : List ( Int, Int, Int )
    , way : List ( Int, Int )
    , tried : List (List ( Int, Int ))
    , shortcut : ( Int, Int )
    }
maze =
    { across =
        [ ( 0, 0, 15 ), ( 1, 1, 4 ), ( 1, 5, 7 ), ( 1, 8, 9 ), ( 1, 10, 11 ), ( 2, 1, 2 ), ( 2, 3, 4 ), ( 2, 7, 8 ), ( 2, 9, 10 ), ( 2, 12, 13 ), ( 3, 3, 5 ), ( 3, 8, 10 ), ( 3, 11, 12 ), ( 4, 2, 3 ), ( 4, 4, 6 ), ( 4, 7, 11 ), ( 4, 12, 14 ), ( 5, 0, 15 ) ]
    , down =
        [ ( 0, 0, 2 ), ( 0, 3, 5 ), ( 1, 3, 5 ), ( 2, 0, 1 ), ( 2, 2, 4 ), ( 3, 4, 5 ), ( 4, 1, 2 ), ( 5, 1, 3 ), ( 6, 1, 4 ), ( 7, 0, 1 ), ( 7, 3, 4 ), ( 8, 1, 3 ), ( 9, 0, 1 ), ( 10, 1, 2 ), ( 11, 1, 3 ), ( 11, 4, 5 ), ( 12, 0, 2 ), ( 12, 3, 4 ), ( 13, 1, 3 ), ( 13, 4, 5 ), ( 14, 1, 4 ), ( 15, 0, 2 ), ( 15, 3, 5 ) ]
    , way =
        [ ( 0, 2 ), ( 0, 1 ), ( 1, 1 ), ( 2, 1 ), ( 2, 2 ), ( 2, 3 ), ( 3, 3 ), ( 3, 4 ), ( 4, 4 ), ( 5, 4 ), ( 6, 4 ), ( 6, 3 ), ( 6, 2 ), ( 7, 2 ), ( 7, 3 ), ( 8, 3 ), ( 9, 3 ), ( 10, 3 ), ( 10, 2 ), ( 9, 2 ), ( 8, 2 ), ( 8, 1 ), ( 9, 1 ), ( 9, 0 ), ( 10, 0 ), ( 11, 0 ), ( 11, 1 ), ( 11, 2 ), ( 12, 2 ), ( 12, 3 ), ( 13, 3 ), ( 13, 2 ), ( 13, 1 ), ( 13, 0 ), ( 14, 0 ), ( 14, 1 ), ( 14, 2 ) ]
    , tried =
        [ [ ( 0, 2 ), ( 1, 2 ), ( 1, 3 ), ( 1, 4 ), ( 2, 4 ) ]
        , [ ( 0, 2 ), ( 0, 3 ), ( 0, 4 ) ]
        , [ ( 2, 1 ), ( 3, 1 ) ]
        , [ ( 4, 0 ), ( 3, 0 ), ( 2, 0 ) ]
        , [ ( 2, 2 ), ( 3, 2 ), ( 4, 2 ), ( 4, 1 ), ( 4, 0 ), ( 5, 0 ), ( 6, 0 ) ]
        , [ ( 3, 3 ), ( 4, 3 ), ( 5, 3 ), ( 5, 2 ), ( 5, 1 ) ]
        , [ ( 6, 4 ), ( 7, 4 ), ( 8, 4 ), ( 9, 4 ), ( 10, 4 ) ]
        , [ ( 10, 3 ), ( 11, 3 ), ( 11, 4 ), ( 12, 4 ) ]
        , [ ( 10, 2 ), ( 10, 1 ) ]
        ]
    , shortcut = ( 14, 6 )
    }


{-| The middle of a cell of the maze, on the canvas.
-}
cell : ( Int, Int ) -> ( Float, Float )
cell ( column, row ) =
    ( 80 + toFloat column * 40, 44 + toFloat row * 40 )


{-| A filled bar: the outline of a rectangle, for `Figure.path`.
-}
bar : Float -> Float -> Float -> Float -> String
bar x y w h =
    String.concat
        [ "M", String.fromFloat x, " ", String.fromFloat y, "h", String.fromFloat w, "v", String.fromFloat h, "h", String.fromFloat -w, "Z" ]


{-| A band along a line that only runs straight across and straight down,
`thick` wide, with square corners.
-}
ribbon : Float -> List ( Float, Float ) -> String
ribbon thick points =
    List.map2
        (\( x1, y1 ) ( x2, y2 ) ->
            bar (min x1 x2 - thick / 2) (min y1 y2 - thick / 2) (abs (x2 - x1) + thick) (abs (y2 - y1) + thick)
        )
        points
        (List.drop 1 points)
        |> String.concat


mazeWalls : Shape
mazeWalls =
    Figure.path
        (String.concat
            (List.map (\( at, from, to ) -> bar (58 + toFloat from * 40) (22 + toFloat at * 40) (toFloat (to - from) * 40 + 4) 4) maze.across
                ++ List.map (\( at, from, to ) -> bar (58 + toFloat at * 40) (22 + toFloat from * 40) 4 (toFloat (to - from) * 40 + 4)) maze.down
            )
        )
        |> Figure.solid


findOrCheck : Figure
findOrCheck =
    let
        ( door, exit ) =
            ( ( 28, 124 ), ( 678, 124 ) )

        through =
            door :: List.map cell maze.way ++ [ exit ]

        head =
            "M678 113L696 124L678 135Z"

        way colour =
            Figure.path (ribbon 8 through ++ head) |> Figure.solid |> Figure.tone colour

        ends =
            [ Figure.note 38 100 "in" |> Figure.middle |> Figure.tone Grey
            , Figure.note 682 100 "out" |> Figure.middle |> Figure.tone Grey
            ]

        deadEnds =
            maze.tried
                |> List.concatMap
                    (\cells ->
                        [ Figure.line (List.map cell cells) |> Figure.dashed |> Figure.tone Purple ]
                            ++ (cells
                                    |> List.reverse
                                    |> List.take 1
                                    |> List.map (\last -> Figure.mark Cross (Tuple.first (cell last)) (Tuple.second (cell last)) |> Figure.small)
                               )
                    )

        ( before, after ) =
            maze.shortcut

        ( wallX, wallY ) =
            maze.way
                |> List.drop (before - 1)
                |> List.head
                |> Maybe.map cell
                |> Maybe.map (Tuple.mapFirst ((+) 20))
                |> Maybe.withDefault ( 0, 0 )

        wrong =
            [ Figure.path (ribbon 8 (door :: List.map cell (List.take before maze.way) ++ [ ( wallX - 8, wallY ) ]))
                |> Figure.solid
                |> Figure.tone Red
            , Figure.line (( wallX + 12, wallY ) :: List.map cell (List.drop (before + after) maze.way) ++ [ exit ])
                |> Figure.dashed
                |> Figure.tone Red
            , Figure.mark Cross wallX wallY
            ]

        asked source answer colour remark =
            [ Figure.chipFrom 60 256 source
            , Figure.arrow ( 68 + Figure.chipWidth source, 256 ) ( 100 + Figure.chipWidth source, 256 )
            , Figure.chipFrom (108 + Figure.chipWidth source) 256 answer |> Figure.tone colour
            , Figure.note (124 + Figure.chipWidth source + Figure.chipWidth answer) 256 remark
            ]
    in
    Figure.steps "find-or-check"
        294
        { alt = "A maze with a door on the left and a way out on the right. First a search wanders into nine dead ends before it finds the way through. Then that way is drawn on its own and ticked. Last, a way that steps through a wall is stopped at that wall with a cross."
        , caption = "Finding is hard work, and easy to get wrong. Checking is quick and plain, and nothing wrong gets past it."
        }
        [ ( "Finding a way through is a search. This one ran into nine dead ends first, the way `findFactors` tests two million candidates."
          , mazeWalls
                :: deadEnds
                ++ way Purple
                :: ends
                ++ asked "findFactors 2021027" "Just ( 1009, 2003 )" Purple "after two million tries"
          )
        , ( "Checking a way that somebody hands you is one walk: no wall crossed, and it ends outside. `isFactoring` is one multiplication."
          , mazeWalls
                :: way Green
                :: Figure.mark Check 682 156
                :: ends
                ++ asked "isFactoring 2021027 ( 1009, 2003 )" "True" Green "one multiplication"
          )
        , ( "A wrong way is stopped at the first wall. So the finder can be clever and buggy: only the checker has to be right."
          , mazeWalls
                :: wrong
                ++ ends
                ++ asked "isFactoring 2021027 ( 1009, 2001 )" "False" Red "nobody is fooled"
          )
        ]



-- INFERENCE RULES


ruleBar : Figure
ruleBar =
    let
        rule name =
            [ Figure.path (bar 180 84 360 4) |> Figure.solid
            , Figure.code 556 86 name |> Figure.bold |> Figure.large |> Figure.tone Purple
            , Figure.note 160 46 "needs" |> Figure.end |> Figure.tone Grey
            , Figure.note 160 128 "gives" |> Figure.end |> Figure.tone Grey
            ]

        fact x y label =
            Figure.tile x y 150 44 label |> Figure.mono |> Figure.large |> Figure.tone Purple

        needs left right =
            [ fact 202 24 left, fact 368 24 right ]

        gives label =
            fact 285 106 label |> Figure.solid

        -- the last letter of the fact on the left, the first of the one on the right
        letters =
            [ Figure.marker 296 34 16 24, Figure.marker 408 34 16 24 ]
    in
    Figure.steps "rule-bar"
        174
        { alt = "A bar with the name of a rule beside it. For Refl nothing is above the bar and a == a is below it. For Trans, a == b and b == c are above and a == c is below. With a == b and c == d above the bar, the space below holds a cross."
        , caption = "Every line of the kernel's list is one of these: a rule, the earlier facts it was handed, and the fact that came out."
        }
        [ ( "Above the bar: the facts a rule needs. Below it: the fact it gives. `Refl` needs none."
          , rule "Refl"
                ++ [ Figure.tile 202 24 316 44 "nothing" |> Figure.ghost |> Figure.tone Grey |> Figure.regular
                   , gives "a == a"
                   ]
          )
        , ( "`Trans` needs two facts that meet in the middle, and gives the fact that leaves the middle out."
          , rule "Trans"
                ++ needs "a == b" "b == c"
                ++ letters
                ++ [ gives "a == c" ]
          )
        , ( "These two do not meet in the middle. `Trans` does not fit, so the kernel refuses and no fact comes out."
          , rule "Trans"
                ++ needs "a == b" "c == d"
                ++ letters
                ++ [ Figure.mark Cross 336 128 |> Figure.large
                   , Figure.note 364 128 "refused" |> Figure.tone Red
                   ]
          )
        ]


gluedSteps : Figure
gluedSteps =
    let
        rows =
            [ ( 82, "Stack.pop ((Stack.push x) s)" )
            , ( 126, "Stack.pop (Stack.Push x s)" )
            , ( 170, "case (Stack.Push x s) of ..." )
            , ( 214, "Just ( x, s )" )
            ]

        row index =
            rows |> List.drop index |> List.head |> Maybe.map Tuple.first |> Maybe.withDefault 0

        column line =
            334 + toFloat line * 56

        expressions =
            rows
                |> List.concatMap
                    (\( y, source ) ->
                        [ Figure.tile 30 (y - 15) 660 30 ""
                        , Figure.code 42 y source
                        ]
                    )

        number shown line =
            Figure.disc (column line) 38 12 (String.fromInt line)
                |> Figure.small
                |> (if line < shown then
                        Figure.tone Purple >> Figure.solid

                    else
                        Figure.tone Grey >> Figure.ghost
                   )

        knob x y =
            Figure.disc x y 5 "" |> Figure.tone Purple |> Figure.solid

        -- one step of evaluation: a thin line from an expression to the next
        stepped line from =
            [ Figure.line [ ( column line, row from ), ( column line, row (from + 1) ) ] |> Figure.tone Purple
            , knob (column line) (row from)
            , knob (column line) (row (from + 1))
            ]

        -- steps glued together: a thick band from the first expression down
        glued line to =
            [ Figure.path (bar (column line - 4) (row 0) 8 (row to - row 0)) |> Figure.solid |> Figure.tone Purple
            , knob (column line) (row 0)
            , knob (column line) (row to)
            ]

        lines =
            [ [ knob (column 0) (row 0) ]
            , stepped 1 0
            , glued 2 1
            , stepped 3 1
            , glued 4 2
            , stepped 5 2
            , glued 6 3
            ]

        upTo shown =
            expressions
                ++ (Figure.words 310 38 "line" |> Figure.end |> Figure.small |> Figure.tone Grey)
                :: List.map (number shown) (List.range 0 6)
                ++ List.concat (List.take shown lines)
                ++ [ Figure.line [ ( 46, 246 ), ( 46, 266 ) ] |> Figure.tone Purple
                   , knob 46 246
                   , knob 46 266
                   , Figure.words 62 256 "one step of evaluation: StepTotal" |> Figure.small
                   , Figure.path (bar 366 246 8 20) |> Figure.solid |> Figure.tone Purple
                   , knob 370 246
                   , knob 370 266
                   , Figure.words 386 256 "steps glued into one fact: Trans" |> Figure.small
                   ]
    in
    Figure.steps "glued-steps"
        292
        { alt = "Four expressions, one under the other, each one step of evaluation after the one above. Across them stand seven columns, one for each of the first seven lines of the kernel's list. Thin lines join neighbours. Thick bands start at the top expression and reach one expression further each time, down to the value."
        , caption = "Lines 0 to 6 of the list above. Each column is one line, and it joins the two expressions its fact says are equal."
        }
        [ ( "Line 0, `Refl`: the left side of the goal equals itself. Everything else is glued onto this."
          , upTo 1
          )
        , ( "Line 1, `StepTotal`: one step of evaluation. Line 2, `Trans`, glues it onto line 0."
          , upTo 3
          )
        , ( "Lines 3 and 4 do it again: one more step, glued on."
          , upTo 5
          )
        , ( "Lines 5 and 6 reach the value. That last band is your `refl`, spelled out."
          , upTo 7
          )
        ]



-- THEOREMS YOU CAN'T FORGE


theoremRoom : Figure
theoremRoom =
    let
        door y name =
            Figure.tile 288 (y - 15) 84 30 name |> Figure.mono |> Figure.pill |> Figure.tone Purple

        theorem x y fact =
            Figure.tile x y 104 34 fact |> Figure.mono |> Figure.tone Purple |> Figure.solid

        -- a floor, four walls over its edge, a sign over the doors, and what is inside
        room =
            [ Figure.path (bar 330 60 360 186) |> Figure.soft |> Figure.tone Purple
            , Figure.path (bar 328 58 364 5 ++ bar 328 243 364 5 ++ bar 328 58 5 190 ++ bar 687 58 5 190) |> Figure.solid
            , Figure.tile 288 24 84 30 "step" |> Figure.mono |> Figure.tone Purple |> Figure.solid
            , Figure.note 278 40 "the only way in" |> Figure.end |> Figure.tone Grey
            , door 100 "Refl"
            , door 144 "Sym"
            , door 188 "Trans"
            , Figure.code 674 88 "Theorem" |> Figure.end |> Figure.bold |> Figure.large |> Figure.tone Purple
            , theorem 570 112 "a == b"
            , theorem 570 154 "b == c"
            , Figure.note 674 224 "one door per rule, a few dozen in all" |> Figure.small |> Figure.end |> Figure.tone Grey
            ]

        search =
            [ Figure.tile 30 120 160 48 "the search" |> Figure.tone Grey
            , Figure.words 110 104 "ordinary Elm code" |> Figure.middle |> Figure.small |> Figure.tone Grey
            ]

        asks colour =
            Figure.arrow ( 194, 150 ) ( 284, 186 ) |> Figure.tone colour
    in
    Figure.steps "theorem-room"
        276
        { alt = "A walled room named Theorem. In its left wall are doors, each with the name of a rule, under a sign that says step. Outside stands the search. A request that fits a rule goes through a door and a new theorem appears inside. A request that fits no rule is turned away at the door. A fact the search built by hand is stopped by the wall."
        , caption = "Every `Theorem` in the room came through a door, so every one of them is allowed by a rule. The search can ask. It cannot climb the wall."
        }
        [ ( "The search asks at a door: rule `Trans`, built on two theorems it was handed before. The rule fits, so `step` answers `Just` a new theorem."
          , room
                ++ search
                ++ [ asks Purple
                   , Figure.arrow ( 376, 188 ) ( 434, 188 ) |> Figure.tone Purple
                   , Figure.code 405 170 "Just" |> Figure.middle |> Figure.bold |> Figure.tone Green
                   , theorem 440 171 "a == c"
                   , Figure.mark Check 544 171 |> Figure.small
                   ]
          )
        , ( "Ask for something no rule allows, and `step` answers `Nothing`. No theorem is made."
          , room
                ++ search
                ++ [ Figure.arrow ( 194, 150 ) ( 263, 178 ) |> Figure.tone Red
                   , Figure.mark Cross 274 183
                   , Figure.code 228 206 "Nothing" |> Figure.middle |> Figure.bold |> Figure.tone Red
                   ]
          )
        , ( "Building one by hand does not compile: the constructor never leaves the kernel's module. Not even a buggy search can hold a forged `Theorem`."
          , room
                ++ search
                ++ [ Figure.arrow ( 110, 172 ) ( 110, 196 ) |> Figure.tone Red
                   , Figure.tile 58 200 104 34 "1 == 2" |> Figure.mono |> Figure.ghost |> Figure.tone Red
                   , Figure.arrow ( 166, 218 ) ( 322, 226 ) |> Figure.tone Red
                   , Figure.mark Cross 330 226
                   , Figure.note 244 246 "does not compile" |> Figure.middle |> Figure.tone Red
                   ]
          )
        ]



-- CERTIFICATES


{-| The twelve kernel rules that prove `popAfterPush`, with the lines each
one is made from: the list the lab of _Inference rules_ prints.
-}
twelveRules : List ( String, String )
twelveRules =
    [ ( "Refl", "" )
    , ( "StepTotal", "" )
    , ( "Trans", "0, 1" )
    , ( "StepTotal", "" )
    , ( "Trans", "2, 3" )
    , ( "StepTotal", "" )
    , ( "Trans", "4, 5" )
    , ( "Refl", "" )
    , ( "Sym", "7" )
    , ( "Trans", "6, 8" )
    , ( "ForAllIntro", "9" )
    , ( "ForAllIntro", "10" )
    ]


{-| The middle of a row of the kernel's list, when the list starts at `top`.
-}
ruleRow : Float -> Int -> Float
ruleRow top index =
    top + 8.5 + toFloat index * 19


{-| The kernel's list as a pile of thin blocks, `x` its left edge and `top`
its top. The first `shown` rows are written out, the rest are still empty.
-}
kernelList : Float -> Float -> Int -> List Shape
kernelList x top shown =
    twelveRules
        |> List.indexedMap
            (\index ( rule, from ) ->
                if index < shown then
                    [ Figure.tile x (ruleRow top index - 8.5) 200 17 "" |> Figure.tone Purple
                    , Figure.code (x + 24) (ruleRow top index) (String.fromInt index) |> Figure.end |> Figure.small |> Figure.tone Grey
                    , Figure.code (x + 34) (ruleRow top index) rule |> Figure.small
                    , Figure.code (x + 136) (ruleRow top index) from |> Figure.small |> Figure.tone Grey
                    ]

                else
                    []
            )
        |> List.concat
        |> (++)
            (if shown < List.length twelveRules then
                [ Figure.tile x (ruleRow top shown - 8.5) 200 (toFloat (List.length twelveRules - shown) * 19 - 2) "" |> Figure.tone Grey |> Figure.ghost ]

             else
                []
            )


{-| One node of a certificate, as a line on its sheet: its number and name.
-}
nodeLine : Float -> Float -> Int -> String -> Shape
nodeLine x y index name =
    Figure.group
        [ Figure.disc (x + 10) y 10 (String.fromInt index) |> Figure.small |> Figure.tone Purple |> Figure.solid
        , Figure.code (x + 30) y name |> Figure.small |> Figure.bold
        ]


certificateUnpacked : Figure
certificateUnpacked =
    let
        sheet =
            [ Figure.paper 40 24 350 242
            , Figure.words 58 48 "certificate" |> Figure.bold
            , Figure.code 58 80 "goal" |> Figure.small |> Figure.bold
            , Figure.code 98 80 "(∀x : a. (∀s : Stack.Stack(a)." |> Figure.small
            , Figure.code 98 98 "(Stack.pop ((Stack.push x) s))" |> Figure.small
            , Figure.code 98 116 "== (Just ( x, s ))))" |> Figure.small
            , Figure.line [ ( 58, 134 ), ( 372, 134 ) ] |> Figure.tone Grey
            , nodeLine 58 156 0 "Compute"
            , Figure.words 178 156 "left side" |> Figure.small |> Figure.tone Grey
            , Figure.code 250 156 "3" |> Figure.bold
            , Figure.words 266 156 "steps" |> Figure.small |> Figure.tone Grey
            , Figure.words 178 176 "right side" |> Figure.small |> Figure.tone Grey
            , Figure.code 250 176 "0" |> Figure.bold
            , Figure.words 266 176 "steps" |> Figure.small |> Figure.tone Grey
            , Figure.marker 246 145 16 22
            , Figure.marker 246 165 16 22
            , Figure.line [ ( 306, 150 ), ( 312, 150 ), ( 312, 182 ), ( 306, 182 ) ] |> Figure.tone Grey
            , Figure.note 320 166 "fuel"
            , nodeLine 58 210 1 "ForAllIntro"
            , Figure.words 178 210 "for every" |> Figure.small |> Figure.tone Grey
            , Figure.code 250 210 "s" |> Figure.bold
            , Figure.words 272 210 "builds on 0" |> Figure.small |> Figure.tone Grey
            , nodeLine 58 240 2 "ForAllIntro"
            , Figure.words 178 240 "for every" |> Figure.small |> Figure.tone Grey
            , Figure.code 250 240 "x" |> Figure.bold
            , Figure.words 272 240 "builds on 1" |> Figure.small |> Figure.tone Grey
            ]

        list shown =
            (Figure.words 480 30 "for the kernel" |> Figure.bold |> Figure.small)
                :: (if shown > 0 then
                        [ Figure.words 616 30 "from" |> Figure.small |> Figure.tone Grey ]

                    else
                        []
                   )
                ++ kernelList 480 44 shown

        -- node 0 becomes rows 0 to 9, nodes 1 and 2 one row each
        first =
            [ Figure.line [ ( 472, ruleRow 44 0 ), ( 464, ruleRow 44 0 ), ( 464, ruleRow 44 9 ), ( 472, ruleRow 44 9 ) ] |> Figure.tone Purple
            , Figure.arrow ( 396, 166 ) ( 460, 166 ) |> Figure.tone Purple
            ]

        others =
            [ Figure.arrow ( 396, 210 ) ( 474, ruleRow 44 10 ) |> Figure.tone Purple
            , Figure.arrow ( 396, 240 ) ( 474, ruleRow 44 11 ) |> Figure.tone Purple
            ]
    in
    Figure.steps "certificate-unpacked"
        294
        { alt = "A sheet of paper headed certificate. It holds the goal and three numbered nodes: Compute, with 3 steps for the left side and 0 for the right marked as fuel, and two ForAllIntro. Beside it is a list of twelve kernel rules. Node 0 points at the first ten of them, nodes 1 and 2 at one each."
        , caption = "The search writes the short sheet. The kernel only ever works through the long list."
        }
        [ ( "The certificate: the goal, and a recipe of three nodes. The two step counts in node 0 are its fuel."
          , sheet ++ list 0 ++ [ Figure.note 580 157 "not unpacked yet" |> Figure.middle |> Figure.tone Grey ]
          )
        , ( "Node 0, `Compute`, unpacks into ten kernel rules: a `StepTotal` and a `Trans` for each of its three steps, and four more around them."
          , sheet ++ list 10 ++ first
          )
        , ( "Nodes 1 and 2 unpack into one `ForAllIntro` each. Three nodes, twelve rules: the same proof, packed and unpacked."
          , sheet ++ list 12 ++ first ++ others
          )
        ]



-- WHAT A PROOF ASSUMES


assumptionCrosses : Figure
assumptionCrosses =
    let
        sign =
            [ Figure.over 35 235 48 "assuming"
            , Figure.over 295 685 48 "fact now held"

            -- the turnstile, drawn large: it is what the lesson is about
            , Figure.path (bar 257 78 4 40 ++ bar 257 96 28 4) |> Figure.solid
            ]

        line number rule =
            [ Figure.words 35 162 "line" |> Figure.small |> Figure.tone Grey
            , Figure.disc 79 162 13 (String.fromInt number) |> Figure.small |> Figure.tone Purple |> Figure.solid
            , Figure.code 101 162 rule |> Figure.bold
            ]

        queued x =
            Figure.tile x 72 124 52 "isQueued op\n== True" |> Figure.mono |> Figure.tone Purple

        assumed =
            queued 73 |> Figure.key "queued"

        starts x =
            Figure.tile x 72 170 52 "safeStart op ==\nstartOperation op"
                |> Figure.mono
                |> Figure.tone Purple
                |> Figure.solid
                |> Figure.key "starts"

        nothing =
            Figure.tile 73 72 124 52 "nothing" |> Figure.regular |> Figure.tone Grey |> Figure.ghost

        paidOff =
            [ nothing
            , queued 313 |> Figure.solid |> Figure.key "queued"
            , Figure.code 468 98 "=>" |> Figure.middle |> Figure.bold |> Figure.large
            , starts 499
            ]
    in
    Figure.steps "assumption-crosses"
        196
        { alt = "A turnstile sign with a space on each side: assuming on the left, the fact now held on the right. On line 0 the statement isQueued op == True stands on both sides. On line 36 it is still on the left, and safeStart op == startOperation op is on the right. On line 37 it has moved to the right, in front of an arrow, and the left is empty. On line 38 the right side is boxed as holding for every op, and ticked."
        , caption = "What a theorem still leans on is written in front of the `⊢`. A proof is finished when nothing is left there."
        }
        [ ( "Line 0, `Assume`: any statement may be written down. The price is in front of the `⊢`: it is only held assuming itself."
          , sign ++ line 0 "Assume" ++ [ assumed, queued 428 |> Figure.solid ]
          )
        , ( "Line 36 is the fact the claim is after. Every line built on line 0 inherits the assumption, so it is still in front."
          , sign ++ line 36 "Trans" ++ [ assumed, starts 405 ]
          )
        , ( "Line 37, `Discharge`: the assumption is paid off. It moves across the `⊢` and becomes the condition of the fact."
          , sign ++ line 37 "Discharge" ++ paidOff
          )
        , ( "Line 38 makes it hold for every `op`. That is the goal, with nothing in front of the `⊢`: the proof is finished."
          , sign
                ++ line 38 "ForAllIntro"
                ++ (Figure.tile 301 62 380 72 "" |> Figure.tone Purple |> Figure.outline)
                :: paidOff
                ++ [ Figure.mark Check 503 162
                   , Figure.note 681 162 "for every op: the goal" |> Figure.end |> Figure.tone Green
                   ]
          )
        ]



-- REPLAYING A PROOF


fourChecks : Figure
fourChecks =
    let
        goal x y =
            Figure.tile x y 110 36 "goal" |> Figure.mono |> Figure.tone Purple |> Figure.solid

        -- a check that is passed is green, the one being made is purple, the others wait
        check passed number x y =
            Figure.disc x y 12 (String.fromInt number)
                |> Figure.small
                |> (if number <= passed then
                        Figure.tone Green >> Figure.solid

                    else if number == passed + 1 then
                        Figure.tone Purple >> Figure.solid

                    else
                        Figure.tone Grey >> Figure.ghost
                   )

        -- what is there from the start: your goal, the certificate, and the four places a check is made
        scene passed =
            [ Figure.note 30 42 "read from your source" |> Figure.small |> Figure.tone Grey
            , goal 84 62
            , Figure.paper 224 24 190 202
            , Figure.words 240 46 "certificate" |> Figure.bold
            , goal 240 62
            , nodeLine 240 128 0 "Compute"
            , nodeLine 240 158 1 "ForAllIntro"
            , nodeLine 240 188 2 "ForAllIntro"
            , Figure.tile 30 236 30 36 "" |> Figure.tone Grey |> Figure.ghost
            , Figure.sym 72 254 "⊢"
            , check passed 1 209 80
            , check passed 2 442 136
            , check passed 3 684 32
            , Figure.line [ ( 139, 102 ), ( 139, 151 ) ] |> Figure.dashed |> Figure.tone Grey
            , Figure.line [ ( 139, 183 ), ( 139, 232 ) ] |> Figure.dashed |> Figure.tone Grey
            , check passed 4 139 167
            ]

        unpacked =
            [ Figure.arrow ( 418, 158 ) ( 466, 158 ) |> Figure.tone Purple ]

        -- the first so many rules are through `step`
        ticks through =
            (Figure.code 666 32 "step" |> Figure.end |> Figure.bold)
                :: List.map (\index -> Figure.mark Check 684 (ruleRow 52 index) |> Figure.small) (List.range 0 (through - 1))

        waiting =
            Figure.tile 84 236 110 36 "" |> Figure.tone Grey |> Figure.ghost
    in
    Figure.steps "four-checks"
        306
        { alt = "On the left the goal read from your source. In the middle a certificate holding a goal and three nodes. On the right the kernel's list of twelve rules. Four numbered places turn green one after the other: the two goals are the same, the nodes become the twelve rules, the rules get their ticks from the top down, and the last theorem is the goal with an empty space in front of the turnstile."
        , caption = "The four checks behind the word Verified. Not one of them asks where the certificate came from."
        }
        [ ( "**1. Same goal.** The goal written in the certificate is the goal read from your source."
          , scene 0 ++ kernelList 470 52 0 ++ [ waiting, Figure.note 570 165 "not unpacked yet" |> Figure.middle |> Figure.tone Grey ]
          )
        , ( "**2. It unpacks.** `expandToSpec` turns every node into kernel rules."
          , scene 1 ++ kernelList 470 52 12 ++ unpacked ++ [ waiting ]
          )
        , ( "**3. Every rule fits.** The kernel takes the rules through `step`, one at a time. Six are through, and line 6 is next."
          , scene 2 ++ kernelList 470 52 12 ++ unpacked ++ ticks 6 ++ [ Figure.marker 470 (ruleRow 52 6 - 8.5) 200 17, waiting ]
          )
        , ( "All twelve are through, and not one came back `Nothing`."
          , scene 3 ++ kernelList 470 52 12 ++ unpacked ++ ticks 12 ++ [ waiting ]
          )
        , ( "**4. It ends at the goal.** The last theorem is that same goal, with nothing in front of the `⊢`. Verified."
          , scene 4
                ++ kernelList 470 52 12
                ++ unpacked
                ++ ticks 12
                ++ [ goal 84 236
                   , Figure.arrow ( 466, ruleRow 52 11 ) ( 198, 256 ) |> Figure.labelled "the last theorem" |> Figure.tone Purple
                   , Figure.seal 62 167 22
                   , Figure.mark Check 62 167 |> Figure.large
                   , Figure.note 62 204 "Verified" |> Figure.middle |> Figure.tone Green
                   ]
          )
        ]



-- WHAT SELF-VERIFIED MEANS


noOtherRoad : Figure
noOtherRoad =
    let
        -- `accept`, what it is handed, and the two roads its code takes
        roads =
            [ Figure.chipFrom 30 92 "prog"
            , Figure.chipFrom 30 124 "goal"
            , Figure.chipFrom 30 156 "cert"
            , Figure.line [ ( 88, 80 ), ( 94, 80 ), ( 94, 168 ), ( 88, 168 ) ]
            , Figure.arrow ( 94, 124 ) ( 120, 124 )
            , Figure.tile 124 96 116 56 "accept" |> Figure.mono |> Figure.bold |> Figure.tone Purple
            , Figure.arrow ( 244, 124 ) ( 368, 124 ) |> Figure.labelled "Spec.derives" |> Figure.mono
            , Figure.tile 372 96 170 56 "the kernel" |> Figure.tone Purple |> Figure.solid
            , Figure.arrow ( 546, 124 ) ( 626, 124 ) |> Figure.labelled "yes"
            , Figure.disc 660 124 30 "True" |> Figure.mono |> Figure.tone Green |> Figure.solid
            , Figure.arrow ( 457, 160 ) ( 457, 194 ) |> Figure.labelled "no"
            , Figure.disc 457 222 24 "False" |> Figure.mono |> Figure.tone Red |> Figure.solid
            , Figure.line [ ( 182, 156 ), ( 182, 222 ) ]
            , Figure.arrow ( 182, 222 ) ( 429, 222 ) |> Figure.labelled "the goals differ"
            ]

        -- a road to `True` that does not pass the kernel
        other colour =
            Figure.arrow ( 182, 92 ) ( 636, 100 ) |> Figure.bend 30 |> Figure.dashed |> Figure.tone colour

        ruledOut =
            [ other Red
            , Figure.mark Cross 409 66
            , Figure.seal 462 40 18
            , Figure.mark Check 462 40
            , Figure.code 488 40 "acceptSound" |> Figure.bold |> Figure.tone Green
            ]
    in
    Figure.steps "no-other-road"
        268
        { alt = "A box named accept is handed a program, a goal and a certificate. One road leads down to False when the goals differ. The other leads through the kernel, which answers True or False. A dashed road that would reach True without the kernel is crossed out and stamped acceptSound. In the end the kernel itself carries a question mark."
        , caption = "What _self-verified_ buys: `accept` cannot say yes on its own. What it does not buy: a proof that the kernel is right."
        }
        [ ( "`accept` asks the kernel and passes its answer on as a `Bool`. A `True` that reached you by another road would be a forged proof."
          , roads
                ++ [ other Grey
                   , Figure.mark Query 409 66
                   , Figure.note 409 38 "another road" |> Figure.middle |> Figure.tone Grey
                   ]
          )
        , ( "`acceptSound` proves there is no other road. Not for the certificates somebody tried: for every program, every goal and every certificate."
          , roads ++ ruledOut
          )
        , ( "The kernel is what checked that proof. So it says nothing about the kernel's own rules: those stay trusted."
          , roads
                ++ ruledOut
                ++ [ Figure.mark Query 542 154
                   , Figure.note 506 192 "it checked that proof, so\nits own rules stay trusted"
                   ]
          )
        ]



-- FILE TO THEOREM


sixStages : Figure
sixStages =
    let
        -- seven things in a row, and between each two of them the stage that turns one into the next
        slot index =
            60 + toFloat index * 98

        station index =
            109 + toFloat index * 98

        names =
            [ "1 Read", "2 Translate", "3 State", "4 Search", "5 Unpack", "6 Replay" ]

        machine now index name =
            Figure.tile (station index - 47) 60 94 32 name
                |> (if index + 1 == now then
                        Figure.tone Purple >> Figure.solid

                    else if index < now then
                        Figure.tone Purple

                    else
                        Figure.tone Grey
                   )

        hands now index =
            if index < now then
                [ Figure.arrow ( slot index + 14, 122 ) ( station index - 16, 100 )
                , Figure.arrow ( station index + 16, 100 ) ( slot (index + 1) - 14, 122 )
                ]
                    |> List.map
                        (if index + 1 == now then
                            Figure.tone Purple

                         else
                            identity
                        )

            else
                []

        label x text =
            Figure.words x
                (if String.contains "\n" text then
                    221.5

                 else
                    214
                )
                text
                |> Figure.small
                |> Figure.middle

        ruled x y reach =
            Figure.line [ ( x, y ), ( x + reach, y ) ] |> Figure.tone Grey

        twig x ( fromX, fromY ) ( toX, toY ) =
            Figure.line [ ( x + fromX, fromY ), ( x + toX, toY ) ] |> Figure.tone Purple

        leaf x ( dx, y ) =
            Figure.disc (x + dx) y 6 "" |> Figure.tone Purple |> Figure.solid

        node x y number =
            [ Figure.disc (x - 14) y 7 number |> Figure.small |> Figure.tone Purple |> Figure.solid
            , ruled (x - 2) y 20
            ]

        made index =
            let
                x =
                    slot index
            in
            case index of
                0 ->
                    [ Figure.paper (x - 28) 126 56 72
                    , ruled (x - 20) 152 34
                    , ruled (x - 20) 162 40
                    , ruled (x - 20) 172 28
                    , ruled (x - 20) 182 36
                    , Figure.code x 214 "Lesson.elm" |> Figure.small |> Figure.middle
                    ]

                1 ->
                    [ twig x ( 0, 136 ) ( -18, 162 )
                    , twig x ( 0, 136 ) ( 18, 162 )
                    , twig x ( -18, 162 ) ( -30, 188 )
                    , twig x ( -18, 162 ) ( -6, 188 )
                    , leaf x ( 0, 136 )
                    , leaf x ( -18, 162 )
                    , leaf x ( 18, 162 )
                    , leaf x ( -30, 188 )
                    , leaf x ( -6, 188 )
                    , label x "parsed"
                    ]

                2 ->
                    [ Figure.tile (x - 44) 126 88 20 "Stack.push" |> Figure.mono |> Figure.small |> Figure.tone Purple |> Figure.solid
                    , Figure.tile (x - 44) 150 88 20 "Stack.peek" |> Figure.mono |> Figure.small |> Figure.tone Purple |> Figure.solid
                    , Figure.tile (x - 30) 178 60 18 "proofs" |> Figure.small |> Figure.regular |> Figure.tone Grey |> Figure.ghost
                    , label x "the program,\nproofs set aside"
                    ]

                3 ->
                    [ Figure.tile (x - 40) 146 80 32 "goal" |> Figure.mono |> Figure.tone Purple |> Figure.solid
                    , label x "what is to\nbe proved"
                    ]

                4 ->
                    Figure.paper (x - 28) 126 56 72
                        :: node x 152 "0"
                        ++ node x 168 "1"
                        ++ node x 184 "2"
                        ++ [ label x "certificate,\n3 nodes" ]

                5 ->
                    [ Figure.path (String.concat (List.map (\row -> bar (x - 38) (127 + toFloat row * 6) 76 4) (List.range 0 11))) |> Figure.solid |> Figure.tone Purple
                    , label x "12 kernel\nrules"
                    ]

                _ ->
                    [ Figure.sym (x - 36) 162 "⊢"
                    , Figure.tile (x - 22) 146 60 32 "goal" |> Figure.mono |> Figure.tone Purple |> Figure.solid
                    , Figure.mark Check (x + 38) 146 |> Figure.small
                    , label x "theorem, with\nnothing assumed"
                    ]

        waiting index =
            [ Figure.tile (slot index - 22) 140 44 44 "" |> Figure.tone Grey |> Figure.ghost ]

        upTo now =
            [ Figure.over 62 352 44 "settle what is being proved" |> Figure.small
            , Figure.over 356 548 44 "can be wrong without harm" |> Figure.small
            , Figure.over 552 646 44 "decides" |> Figure.small
            ]
                ++ List.indexedMap (machine now) names
                ++ List.concatMap (hands now) (List.range 0 5)
                ++ List.concatMap
                    (\index ->
                        if index <= now then
                            made index

                        else
                            waiting index
                    )
                    (List.range 0 6)
    in
    Figure.steps "six-stages"
        258
        { alt = "Six stages in a row: Read, Translate, State, Search, Unpack, Replay. A bracket over the first three says they settle what is being proved, one over the next two says they can be wrong without harm, one over the last says it decides. Under the row, each stage takes one thing and hands on the next: the file Lesson.elm, the parsed file, the program with the proofs set aside, the goal, a certificate of three nodes, twelve kernel rules, and the goal as a theorem with nothing assumed."
        , caption = "`peekAfterPush`, from file to theorem. Each stage takes the thing on its left and makes the thing on its right."
        }
        [ ( "Stage 1 reads your Elm files as text and parses them. The Elm compiler is not involved."
          , upTo 1
          )
        , ( "Stage 2 rewrites your functions as data the prover can run step by step. Proofs are set aside: they are not part of the program."
          , upTo 2
          )
        , ( "Stage 3 turns the claim, its arguments and its conditions into one goal. No proof step has been looked at yet."
          , upTo 3
          )
        , ( "Stage 4 carries out `refl`, and writes down what it finds as a certificate: three nodes."
          , upTo 4
          )
        , ( "Stage 5 unpacks the three nodes into twelve kernel rules."
          , upTo 5
          )
        , ( "Stage 6: the kernel takes every rule through `step`. The last theorem is the goal, with nothing assumed. Only this stage decides."
          , upTo 6
          )
        ]



-- KNOW WHAT YOU TRUST


whatOkStandsOn : Figure
whatOkStandsOn =
    let
        ok y =
            Figure.tile 290 y 140 36 "[OK]" |> Figure.mono |> Figure.bold |> Figure.large |> Figure.tone Green |> Figure.solid |> Figure.key "ok"

        replayed name x y label =
            Figure.tile x y 125 38 label |> Figure.key name

        carries dress =
            [ Figure.tile 170 106 94 54 "kernel"
            , Figure.tile 266 106 98 54 "reading\nyour code"
            , Figure.tile 366 106 94 54 "plumbing"
            , Figure.tile 170 164 290 54 "Elm compiler,\nJavaScript engine"
            , Figure.tile 462 106 88 112 "you:\nthe goal\nsays what\nyou meant"
            ]
                |> List.map dress

        pulledOut =
            [ replayed "search" 24 64 "search" |> Figure.tone Grey |> Figure.ghost
            , replayed "certificate" 571 22 "certificate" |> Figure.tone Grey |> Figure.ghost
            , replayed "unpacking" 571 64 "unpacking" |> Figure.tone Grey |> Figure.ghost
            , Figure.note 86 124 "replayed, so they\ncarry no weight" |> Figure.small |> Figure.middle |> Figure.tone Grey
            , Figure.note 360 42 "still standing" |> Figure.middle |> Figure.tone Green
            ]
    in
    Figure.steps "what-ok-stands-on"
        242
        { alt = "A tower of blocks with [OK] on top. Under it are three blocks: search, certificate, unpacking. Under those are five: kernel, reading your code, plumbing, Elm compiler and JavaScript engine, and you: the goal says what you meant. The three upper blocks are pulled out to the sides and [OK] comes to rest on the five, which are then coloured."
        , caption = "A cleverer search adds nothing to what you rely on. An `[OK]` rests on five things, and the search is not one of them."
        }
        [ ( "Everything that takes part in printing `[OK]` is somewhere in this tower. Which blocks is it really standing on?"
          , ok 24
                :: [ replayed "search" 170 64 "search"
                   , replayed "certificate" 297 64 "certificate"
                   , replayed "unpacking" 424 64 "unpacking"
                   ]
                ++ carries identity
          )
        , ( "Pull out the search, the certificate and the unpacking. Whatever they produce is replayed by the kernel, so `[OK]` stands without them."
          , ok 66 :: pulledOut ++ carries identity
          )
        , ( "These five carry it. If one of them is wrong, an `[OK]` can leave you believing something false about your program."
          , ok 66 :: pulledOut ++ carries (Figure.tone Purple >> Figure.solid)
          )
        ]


trustedModules : Figure
trustedModules =
    let
        core x y w h name =
            Figure.tile x y w h name |> Figure.mono |> Figure.bold |> Figure.tone Purple |> Figure.solid

        helper x y w h name =
            Figure.tile x y w h name |> Figure.mono |> Figure.bold |> Figure.tone Purple

        right y text =
            Figure.words 548 y text |> Figure.small

        left y text =
            Figure.words 172 y text |> Figure.small |> Figure.end
    in
    Figure.still "trusted-modules"
        272
        { alt = "A wall of eight blocks, each named for a module. Spec lies across the top. Under it are Typing on Coverage, with Sites beside them. Under those lies Elm, across the whole width. Under Elm are Numeric on Int64, with Graph beside them. A dashed block for the search and the rest of the prover rests on top of the wall. Beside each block is what it holds: the rules, the types, how code runs, how integers behave, and three small helpers."
        , caption = "The kernel's part of the list, as the test pins it. Among the prover's modules, each of the eight may import only blocks below it. The three drawn in outline are the small helpers."
        }
        [ Figure.tile 190 24 340 28 "the search and the rest of the prover" |> Figure.regular |> Figure.tone Grey |> Figure.ghost
        , core 190 60 340 28 "Spec"
        , core 304 92 226 28 "Typing"
        , helper 304 124 226 28 "Coverage"
        , helper 190 92 110 60 "Sites"
        , core 190 156 340 28 "Elm"
        , core 304 188 226 28 "Numeric"
        , core 304 220 226 28 "Int64"
        , helper 190 188 110 60 "Graph"
        , right 74 "the rules"
        , right 106 "the types"
        , right 138 "whether a case covers\nevery constructor"
        , Figure.line [ ( 536, 192 ), ( 541, 192 ), ( 541, 244 ), ( 536, 244 ) ]
        , right 218 "how integers behave"
        , left 122 "where a function\nis called"
        , left 170 "how code runs, and\nwhich recursion ends"
        , left 218 "which functions\ncall which"
        ]
