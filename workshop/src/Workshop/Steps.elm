module Workshop.Steps exposing (Step, Trace, choices, defaultChoice, explain, plain)

{-| A row shows a calculation or an inference, with exactly one local
explanation. Tildes mark the part being used on that line. An inference
is not a run of the prover. The Elm lab runs it independently.
-}

import OperationLedger as Ledger exposing (Event(..), Status(..))
import Workshop.Undo as Undo


type alias Step =
    { label : String, expression : String, reason : String }


type alias Trace =
    { title : String, rows : List Step }


plain : Step -> String
plain step =
    String.replace "~" "" step.expression


defaultChoice : Int -> Int
defaultChoice n =
    if n == 4 then
        2

    else if List.member n [ 1, 2, 6, 45 ] then
        1

    else
        0


choices : Int -> List String
choices n =
    case n of
        1 ->
            [ "One click", "Two clicks" ]

        2 ->
            [ "Title only", "Whole document" ]

        3 ->
            [ "One title", "Two titles", "Three titles" ]

        4 ->
            [ "Empty", "One title", "Two titles" ]

        5 ->
            [ "Two titles", "One title", "Empty" ]

        6 ->
            [ "One title", "Two titles", "Three titles" ]

        7 ->
            [ "Start on", "Start off" ]

        8 ->
            [ "True", "False" ]

        9 ->
            [ "Unknown", "Empty", "One title", "Two titles" ]

        12 ->
            [ "Any history", "Two titles" ]

        15 ->
            [ "Any number", "7", "42" ]

        16 ->
            [ "Original", "Broken edit" ]

        22 ->
            [ "Off", "On" ]

        26 ->
            [ "No edits", "One edit", "Two edits", "Three edits" ]

        28 ->
            [ "Preview", "Undo" ]

        32 ->
            [ "Queued", "Running", "Finished", "Cancelled" ]

        33 ->
            [ "Queued", "Running", "Finished" ]

        40 ->
            [ "Repeated input", "Smaller input" ]

        43 ->
            [ "Start at 98", "Start at 12" ]

        45 ->
            [ "Start at 7", "Start near the limit" ]

        46 ->
            [ "On paper", "JavaScript", "Eco native" ]

        55 ->
            [ "Finishes", "Loops" ]

        _ ->
            []


test : Int -> Int -> Trace
test n choice =
    let
        t =
            Undo.run n choice

        one =
            Step "Undo once"
                ("{ title = " ++ Undo.value True t.once ++ ", history = ~" ++ Undo.history t.once.history ++ "~ }")
                (if List.length t.before.history == 1 then
                    "Draft was the only saved title. An empty list is exactly right."

                 else
                    "The editor restored Draft but cleared the history. It has already lost Idea."
                )

        next =
            if t.twice then
                [ Step "Undo again"
                    ("{ title = ~" ++ Undo.value True t.after ++ "~, history = " ++ Undo.history t.after.history ++ " }")
                    "There’s no earlier title left. The second call returns the document unchanged."
                ]

            else
                []

        expectedText =
            Undo.value t.titleOnly t.wanted

        actual =
            Undo.value t.titleOnly t.after

        evaluation =
            if t.titleOnly then
                Step "Read the title"
                    ("after.title    →    ~" ++ actual ++ "~")
                    "Read the arrow as “gives us”. The title alone can’t tell us what happened to the history."

            else
                Step "Read the history"
                    ("after.history    →    ~" ++ Undo.history t.after.history ++ "~")
                    ("Our expected document has " ++ "`" ++ Undo.history t.wanted.history ++ "` in its history field.")

        why =
            if t.twice then
                "The title is still Draft. Two clicks should have brought back Idea. We’ve reproduced the bug."

            else if t.titleOnly then
                "This comparison is true. It only asks about Draft, so losing Idea can’t make it fail."

            else if t.passes then
                "Both fields match. There was no earlier title to lose in this example."

            else
                "The titles match but the histories differ. The whole-document check catches the loss on the first click."
    in
    Trace "Evaluation"
        ([ Step "Before"
            ("{ title = " ++ Undo.value True t.before ++ ", history = ~" ++ Undo.history t.before.history ++ "~ }")
            "Final is on screen. The first title in the list is next in line for Undo. Select a row to see what happens there."
         , one
         ]
            ++ next
            ++ [ evaluation
               , Step "Compare"
                    ((if t.titleOnly then
                        actual ++ " == " ++ expectedText

                      else
                        "after.history == " ++ Undo.history t.wanted.history
                     )
                        ++ "    →    ~"
                        ++ (if t.passes then
                                "True"

                            else
                                "False"
                           )
                        ++ "~"
                    )
                    why
               ]
        )


statusName : Status -> String
statusName s =
    case s of
        Queued ->
            "Queued"

        Running ->
            "Running"

        Finished ->
            "Finished"

        Cancelled ->
            "Cancelled"


eventName : Event -> String
eventName event =
    case event of
        Start ->
            "Start"

        Complete ->
            "Complete"

        Cancel ->
            "Cancel"

        ClearHistory ->
            "ClearHistory"


ledger : Int -> Int -> Int -> Trace
ledger n start event =
    let
        before =
            List.drop start [ Queued, Running, Finished, Cancelled ] |> List.head |> Maybe.withDefault Finished

        ev =
            List.drop event [ Start, Complete, Cancel, ClearHistory ] |> List.head |> Maybe.withDefault Start

        result =
            Ledger.applyEvent ev before

        given =
            Ledger.isTerminal before

        name =
            statusName before

        after =
            statusName result

        terminal =
            if Ledger.isTerminal result then
                "True"

            else
                "False"

        conclusion =
            if n == 35 then
                if before == Finished then
                    "The success tick survives. The Finished branch never inspects the event."

                else
                    "This run starts outside the proof. It only promises what happens after success."

            else if n == 39 then
                if before == Cancelled then
                    "The stored status is still Cancelled. This says nothing about bytes already sent."

                else
                    "The proof we wrote only applies when the initial status is Cancelled."

            else if given then
                "This event leaves the upload over. The exact status tells you whether it succeeded or was cancelled."

            else
                "This upload was still active. A rule that starts with an already finished or cancelled upload makes no promise here."

        condition =
            if n == 35 || n == 39 then
                after
                    ++ " == "
                    ++ (if n == 35 then
                            "Finished"

                        else
                            "Cancelled"
                       )

            else
                "isTerminal " ++ after ++ "    →    " ++ terminal
    in
    Trace "Evaluation"
        ([ Step "Start"
            ("~" ++ name ++ "~")
            (if given then
                "The upload is already over."

             else
                "The upload is still waiting or running."
            )
         , Step "Handle the message"
            (name ++ " |> applyEvent ~" ++ eventName ev ++ "~")
            "Look up the starting status first. That chooses which branch handles the incoming message."
         , Step "New status"
            ("~" ++ after ++ "~")
            (if given then
                "This branch keeps the existing status for every message."

             else
                "The event determines what the active upload does next."
            )
         , Step "Check the result" ("~" ++ condition ++ "~") conclusion
         ]
            ++ (if n == 38 && before == Finished then
                    [ Step "Suppose it went wrong"
                        "isTerminal ~Cancelled~    →    True"
                        "Imagine the handler accidentally returned Cancelled. The check would still pass, even though we’d lost the success tick."
                    ]

                else
                    []
               )
        )


pushPop : Int -> Int -> Trace
pushPop n choice =
    let
        specific =
            n == 12 && choice == 1

        broken =
            n == 16 && choice == 1

        history =
            if specific then
                "Push \"Idea\" Empty"

            else
                "s"

        item =
            if specific then
                "\"Draft\""

            else
                "x"

        pair =
            "Just ( " ++ item ++ ", " ++ history ++ " )"

        final =
            if broken then
                "Just ( x, Empty )"

            else
                pair

        pushed =
            if specific then
                "Push \"Draft\" (Push \"Idea\" Empty)"

            else
                "Push x s"
    in
    Trace "Evaluation"
        [ Step "Start"
            (history ++ " |> ~push " ++ item ++ "~ |> pop")
            (if specific then
                "Start with Idea and save Draft on top."

             else
                "Start with any stack s. The new title is x. We need the original stack back when we pop."
            )
        , Step "Open push"
            (pushed ++ " |> ~pop~")
            "The function push builds a Push. That constructor is enough to pick a branch of pop."
        , Step "Open pop"
            ("~" ++ final ++ "~")
            (if broken then
                "The changed line throws away s and puts Empty in its place."

             else
                "The Push branch gives us the title and the history it was saved above."
            )
        , Step "Compare"
            (if broken then
                "Just ( x, ~Empty~ )    vs    Just ( x, s )"

             else
                "~" ++ pair ++ "~ = " ++ pair
            )
            (if broken then
                "If s holds Idea, Empty is wrong. This input disproves the claim."

             else if n == 16 then
                "The result is exactly the expected pair. Both sides are identical, so `refl` can finish."

             else
                "This is the pair we wanted. Neither call needed to count or inspect the older titles."
            )
        ]


row : String -> String -> String -> Step
row label focus reason =
    Step label ("~" ++ focus ++ "~") reason


stack : Int -> Int -> Trace
stack n choice =
    let
        full =
            "Push \"Draft\" (Push \"Idea\" Empty)"

        small =
            "Push \"Draft\" Empty"

        input =
            case choice of
                0 ->
                    full

                1 ->
                    small

                _ ->
                    "Empty"

        bad =
            Undo.run 6 choice

        build names =
            List.foldr
                (\name tail ->
                    "Push \""
                        ++ name
                        ++ "\" "
                        ++ (if tail == "Empty" then
                                tail

                            else
                                "(" ++ tail ++ ")"
                           )
                )
                "Empty"
                names
    in
    case n of
        4 ->
            Trace "Evaluation"
                (row "Start" "Empty" "There’s no saved title yet."
                    :: (if choice > 0 then
                            [ Step "Save Idea" "Empty |> push \"Idea\"    →    ~Push \"Idea\" Empty~" "The first save puts Idea on top of an empty stack." ]

                        else
                            []
                       )
                    ++ (if choice > 1 then
                            [ Step "Save Draft" "Push \"Idea\" Empty |> ~push \"Draft\"~" "The whole previous stack becomes the second argument."
                            , Step "Keep both" "Push \"Draft\" ~(Push \"Idea\" Empty)~" "Draft is on top. We can still find Idea underneath."
                            ]

                        else
                            []
                       )
                    ++ [ row "Peek"
                            (case choice of
                                0 ->
                                    "Nothing"

                                1 ->
                                    "Just \"Idea\""

                                _ ->
                                    "Just \"Draft\""
                            )
                            "Peek reads the most recent title. The stack itself stays intact."
                       ]
                )

        5 ->
            Trace "Evaluation"
                [ row "Start" input "Undo needs to know both the saved title and what will be left for the next click."
                , row "First pop"
                    (case choice of
                        0 ->
                            "Just ( \"Draft\", Push \"Idea\" Empty )"

                        1 ->
                            "Just ( \"Draft\", Empty )"

                        _ ->
                            "Nothing"
                    )
                    (if choice < 2 then
                        "Read the pair. The first part goes on screen. Save the second part as the new history."

                     else
                        "Empty has no title to return."
                    )
                , row "Next pop"
                    (if choice == 0 then
                        "Just ( \"Idea\", Empty )"

                     else
                        "Nothing"
                    )
                    (if choice == 0 then
                        "Keeping the earlier stack made the second Undo possible."

                     else
                        "There’s no earlier edit. Nothing is the right answer here."
                    )
                ]

        6 ->
            Trace "Evaluation"
                [ row "Call" (build bad.before.history ++ " |> badPop") "The most recent title is Draft. Look at what comes after it."
                , Step "Wanted" ("Just ( \"Draft\", ~" ++ build bad.wanted.history ++ "~ )") "The second part must contain every earlier title."
                , Step "Got" "Just ( \"Draft\", ~Empty~ )" "Read the last line of badPop. It always puts Empty in this position."
                , row "Compare"
                    (if bad.passes then
                        "True"

                     else
                        "False"
                    )
                    (if bad.passes then
                        "This input can’t expose the bug. Try two titles."

                     else
                        "One input where the claim fails is enough to disprove “always”. That input is a counterexample."
                    )
                ]

        _ ->
            let
                history =
                    case choice of
                        1 ->
                            "Empty"

                        2 ->
                            "Push \"Idea\" Empty"

                        3 ->
                            "Push \"Idea\" (Push \"Notes\" Empty)"

                        _ ->
                            "older"
            in
            Trace "Evaluation"
                [ row "Pick a history" history "We’ll use the name older for whatever was there before."
                , Step "Save Draft"
                    ("Push \"Draft\" ~"
                        ++ (if choice > 1 then
                                "(" ++ history ++ ")"

                            else
                                history
                           )
                        ++ "~"
                    )
                    "Saving adds one layer around the history."
                , Step "Pop" ("Just ( \"Draft\", ~" ++ history ++ "~ )") "There’s the very same history. We never had to choose what was inside it."
                ]


truth : Bool -> String
truth flag =
    if flag then
        "True"

    else
        "False"


flip : Int -> Int -> Trace
flip n choice =
    let
        input =
            choice == 0

        start =
            truth input

        once =
            truth (not input)

        twice =
            truth (not (not input))

        switch =
            if input then
                "Off"

            else
                "On"

        other =
            if input then
                "On"

            else
                "Off"
    in
    if n == 22 then
        Trace "Evaluation"
            [ Step "Start" ("~" ++ switch ++ "~ |> toggle |> toggle") "Choose one of the two constructors. This gives the first toggle a branch to follow."
            , Step "First toggle" ("~" ++ other ++ "~ |> toggle") ("The " ++ switch ++ " branch returns " ++ other ++ ".")
            , Step "Second toggle" ("~" ++ switch ++ "~ = " ++ switch) "We’re back where we started. Check the other constructor to cover the whole type."
            ]

    else
        Trace "Evaluation"
            [ Step "Choose the input"
                ((if n == 8 then
                    "b = "

                  else
                    "visible = "
                 )
                    ++ "~"
                    ++ start
                    ++ "~"
                )
                "Bool gives us exactly two choices. Work through this one first."
            , Step "Open flipTwice" ("~" ++ start ++ " |> not~ |> not") "Read the pipe from left to right. The first call flips the value."
            , Step "Flip once" ("~" ++ once ++ "~ |> not") "The second call receives the opposite value."
            , Step "Flip again" ("~" ++ twice ++ "~ == " ++ start ++ "    →    True") "The answer matches the starting value. Do the same for the other choice and there are no inputs left."
            ]


eligibility : Int -> Int -> Trace
eligibility n choice =
    let
        op =
            { id = "photo", status = List.drop choice [ Queued, Running, Finished, Cancelled ] |> List.head |> Maybe.withDefault Queued, retries = 0 }

        queued =
            Ledger.isQueued op

        finished =
            Ledger.isFinished op

        result =
            Ledger.safeStart op
    in
    if n == 32 then
        Trace "Evaluation"
            [ row "Status" (statusName op.status) "An upload has exactly one status at a time."
            , Step "Test each part" ("isQueued op    →    ~" ++ truth queued ++ "~\nisFinished op  →    ~" ++ truth finished ++ "~") "Only Queued passes the first test. Only Finished passes the second."
            , Step "Require both" (truth queued ++ " && " ++ truth finished ++ "    →    ~False~") "Try all four statuses. This condition never lets a single upload through, so the promise protects none of them."
            ]

    else
        Trace "Evaluation"
            [ row "Start" (statusName op.status) "We want only a queued upload to start."
            , Step "Guard" ("isQueued op    →    ~" ++ truth queued ++ "~") "This test decides whether the call is reached."
            , row "Branch"
                (if queued then
                    "startOperation op"

                 else
                    "op"
                )
                (if queued then
                    "It’s queued, so we can justify starting it."

                 else
                    "The else branch returns the original upload."
                )
            , row "Result"
                (statusName result.status)
                (if queued then
                    "The upload started."

                 else
                    "The status stayed the same. The call never ran."
                )
            ]


rounding : Int -> Trace
rounding choice =
    let
        initial =
            if choice == 0 then
                7

            else
                9007199254740991

        plus =
            initial + 2

        minus =
            plus - 2

        show =
            String.fromInt
    in
    Trace "Evaluation in this browser"
        [ row "Start" (show initial) "The starting integer can be stored exactly."
        , row "Exact sum"
            (if choice == 0 then
                "9"

             else
                "9007199254740993"
            )
            "This is what you get if you add two on paper."
        , Step "Stored sum"
            (show initial ++ " + 2    →    ~" ++ show plus ++ "~")
            (if choice == 0 then
                "The browser can store nine exactly."

             else
                "The browser rounds the sum down to a number it can store."
            )
        , Step "Subtract two"
            (show plus ++ " - 2    →    ~" ++ show minus ++ "~")
            (if minus == initial then
                "We got the starting count back."

             else
                "We’re one short. The subtraction used the rounded sum."
            )
        ]


explain : Int -> Int -> Int -> Int -> Trace
explain n choice start event =
    case n of
        1 ->
            test n choice

        2 ->
            test n choice

        3 ->
            test n choice

        4 ->
            stack n choice

        5 ->
            stack n choice

        6 ->
            stack n choice

        7 ->
            flip n choice

        8 ->
            flip n choice

        9 ->
            stack n choice

        12 ->
            pushPop n choice

        15 ->
            let
                value =
                    case choice of
                        1 ->
                            "7"

                        2 ->
                            "42"

                        _ ->
                            "x"
            in
            Trace "Proof steps"
                [ row "Input" value "Pick an integer, or leave the choice open by calling it x."
                , Step "Read equal" ("equal " ++ value ++ " " ++ value ++ "    →    ~" ++ value ++ " = " ++ value ++ "~") "This asks us to show that the very same value appears on both sides."
                , row "Finish" "refl" "Every value equals itself. That fact is called reflexivity. The checker’s short name for it is `refl`."
                ]

        16 ->
            pushPop n choice

        22 ->
            flip n choice

        26 ->
            Trace "Proof steps"
                (row "No edits" "append Empty Empty = Empty" "Start with the case we can calculate directly."
                    :: (if choice >= 1 then
                            [ Step "One edit" "append (Push x Empty) Empty = Push x ~Empty~" "Keep x and use the no-edit result for what’s underneath." ]

                        else
                            []
                       )
                    ++ (if choice >= 2 then
                            [ Step "Two edits" "append (Push y (Push x Empty)) Empty = Push y ~(Push x Empty)~" "Keep y and use the one-edit result underneath." ]

                        else
                            []
                       )
                    ++ (if choice >= 3 then
                            [ Step "Three edits" "two = Push y (Push x Empty)\nappend (Push z two) Empty = Push z ~two~" "Call the two earlier edits `two`. Keep z and use the result we just established for two edits." ]

                        else
                            []
                       )
                    ++ [ row "Any length" "append (Push z rest) Empty = Push z rest" "The same step works at any depth. Each finite stack starts at Empty and grows by adding one title at a time." ]
                )

        28 ->
            let
                action =
                    if choice == 0 then
                        "peek"

                    else
                        "pop"
            in
            Trace "Proof steps"
                [ Step "Want" ("~append s Empty~ |> " ++ action ++ "    =    " ++ action ++ " s") "Only the input on the left has changed."
                , row "Use appendEmpty" "append s Empty = s" "The earlier proof says loading nothing preserves the entire history."
                , Step "Replace" ("~" ++ action ++ " s~ = " ++ action ++ " s") "Substitute s for the equal expression inside the call."
                , row "Finish" "refl" "The two calls now match exactly."
                ]

        30 ->
            ledger n start event

        31 ->
            ledger n start event

        32 ->
            eligibility n choice

        33 ->
            eligibility n choice

        35 ->
            ledger n start event

        38 ->
            ledger n start event

        39 ->
            ledger n start event

        40 ->
            if choice == 0 then
                Trace "Evaluation"
                    [ row "Call" "badSize saved" "Suppose saved is Push \"Idea\" Empty."
                    , Step "Open once" "1 + ~badSize saved~" "The function calls itself with the very same stack."
                    , Step "Open again" "1 + (1 + ~badSize saved~)" "Each call waits for another. No call can reach Empty on this input."
                    ]

            else
                Trace "Evaluation"
                    [ row "Change the call" "1 + badSize rest" "This version takes one item off before calling itself."
                    , Step "One saved title" "1 + ~badSize Empty~" "The only title was Idea, so rest is Empty."
                    , Step "Finish" "1 + 0    →    ~1~" "The Empty branch returns zero. Now the waiting addition can finish."
                    ]

        43 ->
            let
                i =
                    if choice == 0 then
                        98

                    else
                        12

                num a =
                    String.fromInt (i + a)

                label a =
                    String.fromInt (modBy 100 (i + a)) |> String.padLeft 2 '0'
            in
            Trace "Evaluation"
                [ row "Count" (num 0 ++ ", " ++ num 1 ++ ", " ++ num 2) "Each edit adds one to the revision number."
                , Step "Display two digits" (label 0 ++ ", " ++ label 1 ++ ", ~" ++ label 2 ++ "~") "Only the last two digits fit."
                , Step "Choose the larger label"
                    (label 2 ++ " > " ++ label 1 ++ "    →    ~" ++ truth (modBy 100 (i + 2) > i + 1) ++ "~")
                    (if i == 98 then
                        "Comparing these labels would pick the older revision, 99."

                     else
                        "That works here. Try the same comparison as the counter passes 99."
                    )
                ]

        45 ->
            rounding choice

        46 ->
            case choice of
                0 ->
                    Trace "Mathematical integers"
                        [ row "Start" "n + 2 - 2" "On paper n can be any integer."
                        , Step "Group" "n + ~(2 - 2)~" "The two fixed amounts cancel."
                        , row "Finish" "n" "There’s no upper limit in this model."
                        ]

                1 ->
                    rounding 1

                _ ->
                    Trace "Signed 64-bit example"
                        [ row "Start at the maximum" "9223372036854775807" "This is the largest positive value in the signed 64-bit model."
                        , row "Add two" "-9223372036854775807" "The next value after the maximum is the minimum, then we add one more."
                        , row "Subtract two" "9223372036854775807" "Crossing that boundary in reverse takes us back to the start."
                        ]

        55 ->
            if choice == 0 then
                Trace "Evaluation"
                    [ Step "Call" "keep ~(1 + 2)~" "Elm evaluates the argument before it calls keep."
                    , row "Argument ready" "keep 3" "Now the function can run."
                    , row "Return" "7" "The function ignores the value it receives."
                    ]

            else
                Trace "Evaluation"
                    [ Step "Call" "keep ~(loop 0)~" "The argument still has to finish."
                    , Step "Open loop" "keep ~(loop 0)~" "The body calls loop again with the same argument."
                    , row "Still waiting" "loop 0" "No value reaches keep. Replacing the entire call by 7 would predict a result the program never returns."
                    ]

        _ ->
            workedExample n


workedExample : Int -> Trace
workedExample n =
    case n of
        10 ->
            Trace "Evaluation"
                [ Step "Call" "saved |> ~push \"Draft\"~" "The title goes into the first argument, draft. The pipe supplies saved as the second, older."
                , Step "Open the definition" "Push ~draft~ older" "Copy the body of push. Capital P builds a stack value."
                , Step "Fill in both names" "Push \"Draft\" ~saved~" "The earlier history stays together. We can work this out without knowing its contents."
                ]

        11 ->
            Trace "Evaluation"
                [ Step "Call" "~Push draft older~ |> pop" "The outer constructor is Push. That rules out the Empty branch."
                , Step "Match" "Push ~x rest~" "The pattern gives us two names. Here x is draft and rest is older."
                , Step "Read the branch" "Just ( ~x, rest~ )" "Look to the right of the arrow in that branch."
                , row "Substitute" "Just ( draft, older )" "Putting the original arguments back tells us precisely what pop returns."
                ]

        13 ->
            Trace "Read the claim"
                [ Step "What we get" "~older |> push draft |> pop~" "This expression produces the pair inside a Just when we undo the save."
                , row "What we need" "Just ( draft, older )" "We want both the saved title and the untouched earlier history."
                , Step "One test" "actual ~==~ expected" "For particular values, Elm compares them and returns True or False."
                , Step "A statement" "~equal~ actual expected" "Here actual and expected stand for the two expressions above. This builds a claim that the prover still has to establish."
                ]

        14 ->
            Trace "Read the proof"
                [ Step "Goal" "claim ~(equal draft draft)~ todo" "What do we want to prove? The title equals itself."
                , Step "Steps" "claim (equal draft draft) ~todo~" "What reason have we supplied? None yet. This is a place to put the reason."
                , row "Verdict" "Unproved" "Elm accepts the types. The proof checker still needs a justification for the claim."
                ]

        17 ->
            Trace "Compare the attempts"
                [ Step "Goal" "~s |> push x |> pop~    =    Just ( x, s )" "The left side is a pair of calls. The right side already shows the result."
                , Step "Allow no work" "~compute 0~" "With zero calculation steps, the calls stay as they are. The two expressions still look different."
                , Step "Try refl" "Push x s |> ~pop~" "This attempt works out the calls before checking for a match."
                , Step "Compare" "~Just ( x, s )~ = Just ( x, s )" "Both sides have become the same expression. Only the method changed."
                ]

        18 ->
            Trace "Use a general proof"
                [ Step "Known" "s |> push ~x~ |> peek    =    Just ~x~" "The proof top works for every item x and stack s."
                , Step "Pick an item" "top ~7~ s" "Pass 7 in the position occupied by x. Leave s open."
                , Step "Result" "s |> push ~7~ |> peek    =    Just ~7~" "The two occurrences of x refer to one item. Both become 7."
                ]

        19 ->
            Trace "Proof steps"
                [ Step "Read the goal" "s |> push ~7~ |> peek    =    Just 7" "This is exactly what we want to know about revision 7."
                , Step "Call top" "top ~7~ s" "The earlier theorem already covers every revision. Choose this one."
                , Step "Check the match" "~s |> push 7 |> peek    =    Just 7~" "The whole statement matches, so the step `use` can finish the proof."
                ]

        20 ->
            Trace "Replace one part"
                [ Step "Preview" "( ~s |> push x |> peek~, s )" "Focus on the first part of the pair. The second part is already what we want."
                , Step "Known" "s |> push x |> peek    =    ~Just x~" "The proof top tells us what we may put in place of the highlighted call."
                , Step "Replace" "( ~Just x~, s )" "Both versions of the first part have the same value. The rest of the pair stays put."
                ]

        21 ->
            Trace "Proof steps"
                [ Step "Find the match" "( ~s |> push x |> peek~, s ) = ( Just x, s )" "The left pair contains the expression covered by `top x s`."
                , Step "Rewrite" "( ~Just x~, s ) = ( Just x, s )" "Replace just that expression using the equality we already proved."
                , Step "Finish" "~refl~ |> rewrite (top x s)" "The pipe passes refl as the step to run after the replacement. Now the pairs match."
                ]

        23 ->
            Trace "Evaluation"
                [ Step "Recent titles" "~Draft, Idea~    +    Notes" "We want the recent edits above the older backup. Read each stack from the top down."
                , Step "Keep Draft" "Draft    +    (~Idea~    +    Notes)" "Set Draft aside. Join the rest of the recent stack to the backup."
                , Step "Keep Idea" "Draft    +    (Idea    +    (~Empty~    +    Notes))" "With no recent titles left, append returns the older stack, Notes."
                , row "Rebuild" "Draft, Idea, Notes" "Put Idea back first, then Draft. The most recent title is still on top."
                ]

        24 ->
            Trace "Evaluation"
                [ Step "Call" "append ~Empty~ Empty" "The first argument chooses the branch."
                , Step "Read the branch" "Empty -> ~older~" "With no recent items, return the second argument."
                , Step "Substitute" "~Empty~ = Empty" "The second argument is Empty too. That proves the zero-title case."
                ]

        25 ->
            Trace "Proof steps"
                [ Step "One more" "append ~(Push x rest)~ Empty" "Keep x in mind and look at the smaller history underneath."
                , Step "Open append" "~append rest Empty~ |> Push x" "The recursive call asks the very same question about rest."
                , Step "Use the smaller fact" "~rest~ |> Push x" "If appending Empty preserves rest, we can replace the call by rest."
                , Step "Rebuild" "~Push x rest~" "That’s the stack we began with. The step has shown how to extend the result by one item."
                ]

        27 ->
            Trace "Proof steps"
                [ Step "Choose the input" "append ~s~ Empty = s" "Append takes a layer off s each time. That’s why we choose `induct s`."
                , Step "Empty" "append Empty Empty = ~Empty~" "The first branch proves the starting case."
                , Step "Push" "append (Push x rest) Empty = Push x ~rest~" "Use the result for rest inside Push. The two stacks now match."
                , row "Finish" "append s Empty = s" "A stack is either Empty or one Push above a smaller stack. This covers every finite stack."
                ]

        29 ->
            Trace "Read the condition"
                [ row "Suppose" "Running" "The user clicks Cancel while an upload is in progress."
                , Step "Send the event" "Running |> applyEvent ~Cancel~" "Look in the Running branch and find the Cancel case."
                , row "Required result" "Cancelled" "This is what the rule promises for this starting state."
                , row "Change the start" "Finished" "A message arriving after success falls outside that promise. We need a separate rule for it."
                ]

        34 ->
            Trace "Check a caller"
                [ Step "Read the requirement" "requires ~(isQueued op)~ (startOperation op)" "Every checked call must establish that the operation is queued."
                , Step "Find the call" "if isQueued op then ~startOperation op~ else op" "The call occurs only in the then branch."
                , Step "Use the guard" "~isQueued op~ = True" "Entering that branch gives us precisely the requirement. Calling startOperation without a guard would need some other justification."
                ]

        36 ->
            Trace "Proof steps"
                [ Step "No messages" "run ~[]~ Finished    =    Finished" "The empty branch returns the input status. This is the starting case."
                , Step "Two messages" "run ~[ Cancel, Start ]~ Finished" "Handle Cancel first. Leave Start until afterwards."
                , Step "First message" "Finished |> ~applyEvent Cancel~ |> run [ Start ]" "Cancel leaves Finished alone. Our one-message proof says any other first event would do the same."
                , Step "What remains" "Finished |> ~run [ Start ]~" "Start also leaves Finished alone. In general we have the same problem again with a shorter list, so we can use the induction result."
                , row "Finish" "Finished" "No finite list of these events can take away a success."
                ]

        37 ->
            Trace "Evaluation"
                [ Step "First retry" "Running |> applyEvent Start    →    ~Running~" "Another request to start doesn’t complete the upload."
                , Step "Second retry" "Running |> applyEvent Start    →    ~Running~" "The next retry sees exactly the same state."
                , row "Repeat" "Running, Running, Running, …" "This sequence could go on forever. Preserving success tells us nothing about whether the upload will reach success."
                ]

        41 ->
            Trace "Evaluation"
                [ Step "Start" "countDown ~2~ 10" "Two steps remain. The second number is the result we’re building up."
                , Step "Move one" "countDown ~1~ 11" "One step remains even though the sum is still 12."
                , Step "Move another" "countDown ~0~ 12" "Zero satisfies the stopping condition."
                , row "Return" "12" "The first argument fell to zero. Following the sum would have hidden that progress."
                ]

        42 ->
            Trace "Count the remaining items"
                [ Step "Start" "2 + 3 = ~5~" "Two items are on the left. Three are on the right."
                , Step "Take one and swap" "3 + 1 = ~4~" "The left side grew, but the two lists together lost one item."
                , Step "Repeat" "1 + 2 = ~3~" "Take the next item from the new left list and swap again."
                , Step "Swap again" "2 + 0 = ~2~" "This time the right list is empty. There are still items on the left."
                , Step "Stop" "0 + 1 = ~1~" "Now the left list is empty. We return the remaining item directly. No further call is needed."
                ]

        44 ->
            Trace "Evaluation"
                [ Step "Try 7" "7 + 2 - 2    →    ~7~" "Adding two gives nine. Subtracting two takes us back."
                , Step "Leave n open" "n + ~(2 - 2)~" "With mathematical integers we can group the fixed amounts."
                , Step "Cancel" "n + ~0~ = n" "The fixed part is zero, whatever n was. This is the arithmetic that `omega` can check."
                ]

        47 ->
            Trace "Count both ways"
                [ Step "One example" "2 + 3 = ~5~" "Two recent titles and three older ones give five after import."
                , Step "No recent titles" "size (append Empty b) = ~size b~" "Append returns b. On the other side the count is zero plus the size of b."
                , Step "One more title" "~1~ + size (append rest b)" "Each Push adds one to the total. The smaller proof tells us how many items are underneath."
                ]

        48 ->
            Trace "Proof steps"
                [ Step "Open size" "1 + ~size (append rest b)~" "Set the top item aside. We need a count for the two smaller histories together."
                , Step "Rewrite" "1 + (~size rest + size b~)" "Use `sizeAppend rest b` to replace the count of their join by the sum of their counts."
                , Step "Regroup" "~(1 + size rest)~ + size b" "Now omega can check the arithmetic. The bracketed amount is exactly the size of the original first stack."
                ]

        _ ->
            insideChecker n


insideChecker : Int -> Trace
insideChecker n =
    case n of
        49 ->
            Trace "Join two facts"
                [ Step "Count the local titles" "localCount = ~2~" "Draft and Idea make two."
                , Step "Count the backup" "~2~ = backupCount" "Notes and Outline also make two."
                , row "Join at 2" "localCount = backupCount" "Both counts equal the same number. The titles themselves are different."
                ]

        50 ->
            Trace "Read the rule"
                [ Step "First fact" "left = ~2~" "Start with the first fact above the line."
                , Step "Second fact" "~2~ = right" "Check that the left side here matches the end of the first fact."
                , row "Conclusion" "left = right" "The shared 2 lets us join the outside ends. That’s the fact below the line."
                ]

        51 ->
            Trace "Record the expression"
                [ row "Try a value" "revision = 7" "For this one call, both functions return seven."
                , Step "From the model" "revision    →    ~EVar \"revision\"~" "The checker keeps the name. Choosing another revision could change this result."
                , Step "Fixed" "7    →    ~EInt 7~" "Here seven is written into the program. Changing the input can’t change it."
                ]

        52 ->
            Trace "Record the call"
                [ Step "Find the function" "fn = ~EGlobal \"Stack.push\"~" "Record which definition the name push refers to."
                , Step "First argument" "firstCall = EApp fn ~(EVar \"draft\")~" "Applying push to the draft leaves a function expecting a history."
                , Step "Second argument" "EApp firstCall ~(EVar \"older\")~" "The pipe supplies older to that function. There are two applications even though only one function name is written."
                ]

        53 ->
            Trace "Read the request"
                [ Step "Name the input" "x    →    ~EVar \"x\"~" "This records an expression that refers to the input."
                , Step "State a fact" "~FEq~ (EVar \"x\") (EVar \"x\")" "An equality takes those two expressions and makes a statement the checker can judge."
                , Step "Suggest a method" "claim (equal x x) ~refl~" "Changing the method can change how the proof goes. It leaves the requested statement alone."
                ]

        54 ->
            Trace "Read the request"
                [ Step "Input" "~x : Int~" "The proof takes an integer called x. We haven’t picked an integer."
                , Step "Body" "~x = x~" "Both uses of x refer to that same choice."
                , Step "Bind the name" "~∀ x : Int.~ x = x" "Read the start aloud as “for every integer x”. It tells us which values the body has to cover."
                ]

        56 ->
            Trace "Read the saved proof"
                [ Step "Line 0" "0    ~x = x~" "Start with the rule that a value equals itself. It needs no earlier lines."
                , Step "Refer back" "1    use line ~0~" "The next instruction points to the result we just checked."
                , Step "Line 1" "1    ~∀ x : Int.~ x = x" "We made no special assumption about x. The same reasoning works for every integer."
                ]

        57 ->
            Trace "Join two calculations"
                [ Step "Calculate" "1 + 2 = ~3~       6 // 2 = ~3~" "Both results are three. Right now they both sit on the right."
                , Step "Reverse the second" "~3~ = 6 // 2" "Any true equality still holds when we swap the sides."
                , Step "Join" "1 + 2 = ~3~ = 6 // 2" "Now the two facts meet at 3."
                , row "Conclusion" "1 + 2 = 6 // 2" "Transitivity lets us keep the two outer expressions."
                ]

        58 ->
            Trace "Evaluation"
                [ Step "Start" "s |> ~push x~ |> peek" "We want to calculate the left side until we reach Just x."
                , Step "Open push" "~Push x s~ |> peek" "The first call builds a nonempty stack."
                , Step "Open peek" "case ~Push x s~ of …" "The second call exposes a case expression. We still need to pick a branch."
                , Step "Match Push" "~Just x~" "The Push branch returns the item. That took three small steps. The right side already said Just x."
                ]

        59 ->
            Trace "Count the rules"
                [ Step "Begin both sides" "1 + 1 = ~2~" "Give each side its starting equality with itself."
                , Step "Three calculations" "2 + 3 × 2 = ~8~" "Each calculation uses one rule for the change and one to join it to the previous result."
                , Step "Join the sides" "8 + 2 = ~10~" "Reverse one chain and join them at the shared answer."
                , Step "Cover the inputs" "10 + 2 = ~12~" "Account for every history and every item. A short saved instruction can stand for several rule applications."
                ]

        60 ->
            Trace "Check the join"
                [ Step "Read the inputs" "x = ~y~       ~y~ = z" "Each input is a fact that’s already been checked."
                , Step "Join" "Just ~(x = z)~" "The middle expressions match. The kernel can return a checked theorem about the outer two."
                , Step "Try a gap" "x = ~y~       ~w~ = z" "Suppose y and w are different expressions. These facts no longer meet."
                , row "Reject" "Nothing" "The rule cannot manufacture a missing link."
                ]

        61 ->
            Trace "Track the assumption"
                [ Step "Given" "~x = 7~" "This condition is available because of `when`."
                , Step "Calculate" "~7 > 0~" "Seven is positive. Put seven in place of x."
                , Step "Keep the condition" "x = 7 ~⊢~ x > 0" "Read this as “given that x is seven, we can show x is positive”. We still rely on that condition."
                ]

        62 ->
            Trace "Check the implication"
                [ Step "Choose 7" "~7 = 7~ ⇒ 7 > 0" "The condition holds, so we have to show seven is positive. It is."
                , Step "Choose 3" "~3 = 7~ ⇒ 3 > 0" "Three isn’t seven. The rule makes no demand here."
                , Step "Choose 0" "~0 = 7~ ⇒ 0 > 0" "Even though zero isn’t positive, it still can’t break this promise. The promise only applies at seven."
                ]

        63 ->
            Trace "Move the condition"
                [ Step "Before" "~x = 7~ ⊢ x > 0" "At this point we rely on an assumption outside the result."
                , Step "After" "⊢ ~x = 7 ⇒~ x > 0" "We’ve made the result conditional. Now nothing is needed to the left of the turnstile."
                , row "Read it" "x = 7 ⇒ x > 0" "If x equals seven, x is positive. We preserved the restriction in the statement itself."
                ]

        64 ->
            Trace "Check the goal"
                [ Step "Requested" "~∀ x : Int.~ x = x" "The proof must cover every integer."
                , Step "One number" "~7 = 7~" "True, but it answers only one instance."
                , Step "Local name" "~x = x~" "This still refers to an input specific to the current proof."
                , Step "Close the proof" "~∀ x : Int.~ x = x" "Now the input is bound, no assumptions are left over, and the conclusion matches the request."
                ]

        65 ->
            Trace "Replay the evidence"
                [ Step "Original goal" "s |> push x |> peek    =    ~Just x~" "Keep the saved instructions that establish this exact result."
                , Step "Change the method" "claim (equal … (Just x)) ~todo~" "A different hint leaves the goal alone. The checker can still try the saved instructions."
                , Step "Change the goal" "s |> push x |> peek    =    ~s |> push x |> peek~" "This new claim is true too. The old certificate proves a different claim ending in Just x. Replay has to reject the mismatch."
                ]

        66 ->
            Trace "Check a reference"
                [ Step "First line" "available = ~[ 0 ]~" "The checker has only finished instruction zero."
                , Step "Next instruction" "line 1 needs line ~99~" "Look up that reference among the earlier results."
                , row "Reject" "Nothing" "No line 99 exists. Accepting the proof here would let a missing fact pass as evidence."
                ]

        67 ->
            Trace "Evaluation"
                [ Step "Expand" "Check.expandToSpec prog cert    →    ~Nothing~" "A bad reference stops expansion."
                , Step "Use the fallback" "Maybe.withDefault [] Nothing    →    ~[]~" "There are no rule applications to check."
                , Step "Look for a conclusion" "Spec.derives prog goal []    →    ~False~" "An empty sequence has no final theorem. It cannot establish the goal."
                ]

        68 ->
            Trace "Follow the fold"
                [ Step "Start" "~startingState~" "The table contains no earlier results."
                , Step "Instruction 0" "Check.expandStep prog node0 ~startingState~" "Expand the first instruction. Store where its result ended up in the new state."
                , Step "Instruction 1" "Check.expandStep prog node1 ~stateAfter0~" "Now a reference to line zero can find the result in that updated table."
                , Step "Remaining instructions" "List.foldl (Check.expandStep prog) ~stateAfter1~ rest" "The same argument must work from this state too. That’s why the proof allows any starting state."
                ]

        _ ->
            Trace "Follow acceptSound"
                [ Step "Goal" "~Check.accept prog goal cert~ = True" "Suppose the checker accepts. We need to show that the expanded rules establish this same goal."
                , Step "Change how we expand" "rewrite ~(expandedTrace prog cert)~" "This earlier equality says the loop and the fold return the same expansion. Substitute the fold for the loop."
                , Step "Use the matching proof" "~acceptFoldSound prog goal cert~ |> use" "That theorem already establishes the result for the fold. After the replacement its conclusion matches our goal."
                , Step "Conclusion" "~Spec.derives prog goal~ expandedRules" "The expanded rules justify the requested claim. That still leaves us responsible for asking the right question about Undo."
                ]
