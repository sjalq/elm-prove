module Workshop.Lessons.Undo exposing (first, lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ first, skill2, skill3, skill4, skill5, skill6 ]


first : Lesson
first =
    { number = 1
    , slug = "claim-or-value"
    , group = "Catch the Undo bug"
    , title = "Turn a bug report into a claim"
    , heading = "How to catch an Undo bug with a precise claim"
    , needs = []
    , situation = "Say you’re building a text editor. A user reports, “Undo works once. Then nothing happens.” You want a test that catches this bug."
    , need = "First, you need a **claim** the test can check. That’s a statement about the result that can be true or false."
    , walk = "Let’s rename a document twice. `\"Idea\"`, `\"Draft\"` and `\"Final\"` are just titles, each an Elm `String`. Our claim is “Undo twice restores Idea.”"
    , code = "before =\n    { title = \"Final\", history = [ \"Draft\", \"Idea\" ] }\n\n\nafter =\n    before |> undo |> undo\n\n\npasses =\n    after.title == \"Idea\""
    , explanation = "`after.title` tells us what happened. `after.title == \"Idea\"` checks what we expected after two clicks."
    , rule = "Try the one-click test. It passes. Even proving that the first click always restores the right title would leave this bug untouched. In proofs, a claim is also called a **proposition**."
    , guide =
        question
            "A teammate checks the title after one Undo on a thousand documents. Can that catch a failure on the second click?"
            ( "No. The first click still restores the right title.", "More documents won’t make the test check the second click." )
            ( "Yes. One of them must have a long enough history.", "Even with a thousand earlier titles, the test stops after one click." )
    , solo =
        question
            "A Save test reopens a note and checks the title. A user says the last paragraph vanished. Which claim tests their report?"
            ( "`reopened.body == original.body`", "The paragraph is part of the body. Comparing the two bodies would expose the loss." )
            ( "`reopened.title == original.title`", "The title can survive even if the body is empty." )
    , review =
        question
            "A shop shows the correct total but charges the card twice. Which claim would catch that?"
            ( "`List.length charges == 1`", "The number of charges is the part that went wrong." )
            ( "`displayedTotal == expectedTotal`", "The number of charges is the part that went wrong." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill2 : Lesson
skill2 =
    { number = 2
    , slug = "equal-results"
    , group = "Catch the Undo bug"
    , title = "Check what Undo keeps"
    , heading = "How to catch lost edits by comparing the whole result"
    , needs = [ 1 ]
    , situation = "You want to catch the bug on the first click. The title changes from Final back to Draft, just as it should. Where can you spot the loss?"
    , need = "The next Undo needs Idea. Check both the title on screen and the titles still available."
    , walk = "Let’s compare the whole document. The newest saved title comes first in `history`."
    , code = """before =
    { title = "Final", history = [ "Draft", "Idea" ] }


after =
    undo before


passes =
    after == { title = "Draft", history = [ "Idea" ] }"""
    , explanation = "The title is right, but `history` is empty. That’s why the second click did nothing."
    , rule = "An **equality** says two expressions have the same value. Elm’s `==` checks every field here. On paper we’ll use a single `=` for equality."
    , guide =
        question
            "The editor keeps one title, but it saves Final instead of Idea. Which check will catch it?"
            ( "`after.history == [ \"Idea\" ]`", "We checked which title survived." )
            ( "`List.length after.history == 1`", "A history containing only Final has length one too." )
    , solo =
        question
            "A cart shows a blue shirt where you ordered a red one. The price is unchanged. Which comparison catches the bug?"
            ( "Compare each item and its colour.", "The colour is the part that changed." )
            ( "Compare the total and the number of items.", "Both shirts cost the same, and there’s still one shirt." )
    , review =
        question
            "Which result lets you restore Idea next?"
            ( "`{ title = \"Draft\", history = [ \"Idea\" ] }`", "The next Undo reads the first title in the history." )
            ( "`{ title = \"Draft\", history = [] }`", "The next Undo reads the first title in the history." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill3 : Lesson
skill3 =
    { number = 3
    , slug = "one-working-input"
    , group = "Catch the Undo bug"
    , title = "Choose an input that matters"
    , heading = "How to expose a bug by changing the test input"
    , needs = [ 2 ]
    , situation = "Your teammate checks the entire document, yet their test passes. They only renamed it once."
    , need = "To catch a lost edit, start with something the first Undo has to keep."
    , walk = "Let’s run that same test with one saved title and then with two."
    , code = """before =
    { title = "Final", history = [ "Draft" ] }


after =
    undo before


passes =
    after == { title = "Draft", history = [] }"""
    , explanation = "Undo always empties the history in this version. That happens to be correct when Draft is the only saved title."
    , rule = "One passing example settles “does it **ever** work?” An example that shows it does is called a **witness**. To say it **always** works, we still need to cover the other inputs."
    , guide =
        question
            "Why did checking the whole document pass with one saved title?"
            ( "There was nothing older to lose.", "Removing the only title ought to leave an empty history." )
            ( "The function preserved the older titles.", "Try giving it Idea to keep." )
    , solo =
        question
            "A sort accidentally removes duplicates. Which input can expose that bug?"
            ( "`[ 2, 1, 2 ]`", "The sorted list must still contain two copies of 2." )
            ( "`[ 3, 2, 1 ]`", "That input has no duplicate to lose." )
    , review =
        question
            "What does one accepted email address establish about a filter?"
            ( "It accepts at least one address.", "The address you tried is one witness." )
            ( "It accepts all valid addresses.", "The address you tried is one witness." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill4 : Lesson
skill4 =
    { number = 4
    , slug = "build-a-stack"
    , group = "Catch the Undo bug"
    , title = "Save edits in a stack"
    , heading = "How to undo edits in the right order with a stack"
    , needs = [ 2 ]
    , situation = "You’re implementing Undo. When the title changes from Idea to Draft to Final, you need to get Draft back before Idea."
    , need = "A **stack** keeps the latest item on top. In the project’s `Stack.elm`, `push` puts an item there."
    , walk = "Let’s save the old title before each rename. Final stays on screen."
    , code = "type Stack a\n    = Empty\n    | Push a (Stack a)\n\n\npush draft older =\n    Push draft older\n\n\nhistory =\n    Empty\n        |> push \"Idea\"\n        |> push \"Draft\""
    , explanation = "First we save Idea, then Draft. The function `push` uses the constructor `Push` to keep the previous history underneath."
    , rule = "`peek` reads the top title without removing it. If the stack is empty it returns `Nothing`."
    , guide =
        question
            "You saved Idea, then Draft. Which title does `peek history` offer to restore?"
            ( "`Just \"Draft\"`", "Draft was the last title we saved." )
            ( "`Just \"Idea\"`", "Idea went on first, so it sits underneath Draft." )
    , solo =
        question
            "Start empty. Save Red, then Blue, then Green. Where is Red?"
            ( "At the bottom, just above `Empty`.", "Every new save wraps the previous stack." )
            ( "At the top.", "Draw the outermost constructor first." )
    , review =
        question
            "What does `peek Empty` return?"
            ( "`Nothing`", "There is no saved draft to read." )
            ( "`Just Empty`", "There is no saved draft to read." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/src/Stack.elm", "Stack.elm" )
    }


skill5 : Lesson
skill5 =
    { number = 5
    , slug = "promise-the-rest"
    , group = "Catch the Undo bug"
    , title = "Return the title and the rest"
    , heading = "How to keep Undo working by returning the rest"
    , needs = [ 4 ]
    , situation = "After restoring Draft, you want to be able to restore Idea too."
    , need = "You need the latest title and everything underneath it. The project’s `pop` returns both."
    , walk = "Let’s see what `pop` gives the editor on each click."
    , code = """pop saved =
    case saved of
        Empty ->
            Nothing

        Push draft older ->
            Just ( draft, older )"""
    , explanation = "`Push draft older` gives us the two pieces of a nonempty stack. `Nothing` means there was no title to restore."
    , rule = "Call the title `x` and the earlier stack `s`. Save `x` on top of `s`, then take it off. We want `Just ( x, s )` back. Using the same `s` says every earlier edit must survive."
    , guide =
        question
            "What should the second click return when only Idea is left?"
            ( "`Just ( \"Idea\", Empty )`", "The last pop succeeds. After that the history is empty." )
            ( "`Nothing`", "The history contains one title when we start." )
    , solo =
        question
            "You save Draft above a stack called `older`. Which result rules out losing earlier titles?"
            ( "`Just ( \"Draft\", older )`", "The second slot returns the stack you started with." )
            ( "`Just ( \"Draft\", Empty )`", "What happens if older contains Idea?" )
    , review =
        question
            "What is the result of popping an empty stack?"
            ( "`Nothing`", "An empty string would be a real draft." )
            ( "`Just ( \"\", Empty )`", "An empty string would be a real draft." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/proofs/StackProofs.elm", "roundTrip" )
    }


skill6 : Lesson
skill6 =
    { number = 6
    , slug = "break-the-promise"
    , group = "Catch the Undo bug"
    , title = "Find a counterexample"
    , heading = "How to disprove an “always” claim with one counterexample"
    , needs = [ 3, 5 ]
    , situation = "A teammate says their new `pop` always returns the older titles intact. You want to show them exactly where it fails."
    , need = "A **counterexample** is one input for which a claim is false. One is enough to settle an “always” claim."
    , walk = "Here’s the changed function. Try saving just Draft. Then put Idea underneath it."
    , code = """badPop saved =
    case saved of
        Empty ->
            Nothing

        Push draft older ->
            Just ( draft, Empty )"""
    , explanation = "Undo should return Draft with Idea left over. This version always puts `Empty` in the second slot, so Idea disappears."
    , rule = "To explain a counterexample, show the input, the result you expected and what you actually got."
    , guide =
        question
            "`badPop` returns the newest title and an empty history. How many saved titles do you need to show it loses an edit?"
            ( "Two.", "Removing the top must leave at least one draft behind." )
            ( "One.", "With one draft, an empty remainder is correct." )
    , solo =
        question
            "Someone claims reversing a list always leaves it unchanged. Which input disproves that?"
            ( "`[ 1, 2 ]`", "Reversing two different items changes the order." )
            ( "`[ 1, 1 ]`", "Can you tell which identical item came first?" )
    , review =
        question
            "Can one failing example settle a claim about every history?"
            ( "Yes, it disproves the claim.", "One failure is enough to rule out “every”." )
            ( "No, you must try every length.", "One failure is enough to rule out “every”." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/src/Stack.elm", "peek" )
    }
