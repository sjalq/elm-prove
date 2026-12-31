module Workshop.Lessons.Termination exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill40, skill41, skill42 ]


skill40 : Lesson
skill40 =
    { number = 40
    , slug = "termination"
    , group = "Keep the editor responsive"
    , title = "Spot a recursive loop"
    , heading = "How to find a loop by tracing the next call"
    , needs = [ 23 ]
    , situation = "The editor freezes when you open the Undo menu, even with a single saved title. The function that counts edits compiles. Where does it get stuck?"
    , need = "You need to check that the calculation finishes. That property is called **termination**."
    , walk = "Let’s follow the recursive call with just Idea on the stack. Which stack does the next call receive?"
    , code = """badSize saved =
    case saved of
        Empty ->
            0

        Push _ rest ->
            1 + badSize saved"""
    , explanation = "The function finds `rest` but calls itself on `saved` again. Change the last line to `1 + badSize rest`. The next call now receives `Empty` and returns zero."
    , rule = "A **total function** produces a defined result for every allowed input. Showing that a count always finishes still leaves a separate question. Does it return the right number?"
    , guide =
        question
            "For a nonempty stack, `badSize saved` returns `1 + badSize saved`. Why does it get stuck even with one draft?"
            ( "The recursive call receives exactly the same stack.", "Nothing gets smaller." )
            ( "Adding one to zero is impossible.", "Compare the argument with the name next to the function definition." )
    , solo =
        question
            "A function returns zero for every stack. Which claim is true?"
            ( "It terminates on every stack.", "Returning a wrong value still ends the calculation." )
            ( "It counts every stack correctly.", "Try a one-item stack." )
    , review =
        question
            "Does a matching Elm type alone rule out an infinite recursive call?"
            ( "No.", "The body can call itself unchanged." )
            ( "Yes.", "The body can call itself unchanged." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Elm.elm", "isStructurallyTerminating" )
    }


skill41 : Lesson
skill41 =
    { number = 41
    , slug = "measure"
    , group = "Keep the editor responsive"
    , title = "Count the work left"
    , heading = "How to prove a loop stops by measuring what’s left"
    , needs = [ 40 ]
    , situation = "You’ve changed a loop so one argument gets bigger while another gets smaller. You want to make sure it still finishes."
    , need = "A **termination measure** counts the work left. It needs to decrease on every recursive call and have a lower limit."
    , walk = "Let’s follow `countDown 2 10`. Each step takes one from `n` and adds one to `acc`."
    , code = """countDown n acc =
    if n <= 0 then
        acc

    else
        countDown (n - 1) (acc + 1)"""
    , explanation = "The first argument goes from 2 to 1 to 0. The second goes from 10 to 11 to 12. Their sum never changes, so the sum can’t tell us how close we are to stopping."
    , rule = "Use the number of steps remaining. Here it’s `n` while positive, and zero once `n <= 0`. Subtracting one without a stopping condition could go on forever."
    , guide =
        question
            "Each call reduces `n` by one and increases `acc` by one. Why can’t we use `n + acc` to show we’re getting closer to stopping?"
            ( "It stays constant.", "One unit moves from one argument to the other." )
            ( "It becomes negative immediately.", "Add the two numbers on each line." )
    , solo =
        question
            "What if you remove the stopping test and always call with `n - 1`?"
            ( "The argument keeps decreasing with no reason to stop.", "There are always smaller mathematical integers." )
            ( "Decreasing alone still proves termination.", "What happens at zero?" )
    , review =
        question
            "Which variable grows while the loop finishes?"
            ( "`acc`", "The accumulator receives the units counted down." )
            ( "`n`", "The accumulator receives the units counted down." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/merge/src/Merge.elm", "countDown" )
    }


skill42 : Lesson
skill42 =
    { number = 42
    , slug = "weave"
    , group = "Keep the editor responsive"
    , title = "Prove a merge finishes"
    , heading = "How to prove a merge stops by counting both lists"
    , needs = [ 41 ]
    , situation = "You want to display edits from two authors in turn. The project’s `weave` takes one item from the left and swaps the lists. The left list can grow."
    , need = "You need a measure that still decreases when the lists swap places. Count all the edits left across both lists."
    , walk = "Let’s start with two edits on the left and three on the right. Take one edit and swap."
    , code = """weave xs ys =
    case xs of
        [] ->
            ys

        x :: rest ->
            x :: weave ys rest"""
    , explanation = "After the first call, the left list grows from two to three. But the total falls from five to four. Each recursive call removes exactly one item. When the left list is empty, the function returns immediately."
    , rule = "`terminatesBy` tells elm-prove which measure to check for a call. Here it’s the sum of the two lengths. Try writing that sum in the exercise."
    , guide =
        question
            "`weave` starts with two items on the left and three on the right. How many items go into the first recursive call?"
            ( "Four.", "One item has gone into the result." )
            ( "Five.", "How many inputs have been consumed?" )
    , solo =
        question
            "The left list has one item and the right one has ten. Why can’t the length of the left list alone justify this call?"
            ( "It jumps from one to ten.", "The right list becomes the new left list." )
            ( "It already equals zero.", "Follow the swap in the recursive call." )
    , review =
        question
            "Does proving weave stops establish that it keeps every item?"
            ( "No.", "You would need a separate claim about the output." )
            ( "Yes.", "You would need a separate claim about the output." )
    , labs = [ 29 ]
    , challenge = Just 29
    , source = Just ( "examples/merge/proofs/MergeProofs.elm", "weaveTerminates" )
    }
