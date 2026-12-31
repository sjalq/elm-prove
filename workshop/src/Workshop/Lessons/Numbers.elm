module Workshop.Lessons.Numbers exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill43, skill44, skill45, skill46, skill47, skill48 ]


skill43 : Lesson
skill43 =
    { number = 43
    , slug = "model"
    , group = "Get the draft count right"
    , title = "Choose the arithmetic rules"
    , heading = "How to catch a counter bug by checking the wraparound rule"
    , needs = [ 7 ]
    , situation = "The editor uses a two-digit revision label to decide which draft is newer. That works from 12 to 13. What happens at 99?"
    , need = "You need to know how the counter handles its largest value. A **model** is the set of rules you use to reason about a program."
    , walk = "Let’s compare ordinary counting with a label that has room for only two digits."
    , code = ""
    , explanation = "A revision labelled 00 can be newer than one labelled 99. Comparing the labels as numbers would choose the wrong draft."
    , rule = "A proof that adding one always increases an ordinary integer is valid under those rules. To use it for the editor, you’d need to show the counter never wraps."
    , guide =
        question
            "Which starting value breaks “the displayed number always increases”?"
            ( "99.", "The next display after 99 is 00." )
            ( "98.", "Look for the point where the rows disagree." )
    , solo =
        question
            "A test confirms the label increases from 12 to 13. Does that settle the boundary?"
            ( "No, both models agree there.", "That particular input cannot distinguish the rules." )
            ( "Yes, the operation was addition.", "Try the largest displayable number." )
    , review =
        question
            "Can one calculation obey two different sets of rules on a small input?"
            ( "Yes.", "The rules may only disagree at larger values." )
            ( "No.", "The rules may only disagree at larger values." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill44 : Lesson
skill44 =
    { number = 44
    , slug = "omega"
    , group = "Get the draft count right"
    , title = "Prove a counting rule"
    , heading = "How to prove a counting rule with integer arithmetic"
    , needs = [ 43, 17 ]
    , situation = "You add two edits and undo both. You want the menu to show the original count, no matter how many edits you started with."
    , need = "First use ordinary mathematical integers, which have no largest value. The project has a proof step called `omega` for arithmetic like this."
    , walk = "Let’s check what adding two and subtracting two does, first to 7 and then to any integer `n`."
    , code = """balance : Int -> Proof
balance n =
    claim (equal (n + 2 - 2) n) omega"""
    , explanation = "The two added units and the two removed units cancel. That leaves `n` on both sides."
    , rule = "`omega` collects the fixed amounts and compares the remaining terms. Whether the same proof applies in the browser depends on how the browser stores numbers."
    , guide =
        question
            "In `n + 2 - 2`, which amounts cancel?"
            ( "The added 2 and the subtracted 2.", "The changes sum to zero." )
            ( "The starting value and the added 2.", "Leave the starting count alone." )
    , solo =
        question
            "You add three drafts and remove two. Which final count should the proof ask for?"
            ( "`n + 1`", "One extra draft remains." )
            ( "`n`", "Work out the net change first." )
    , review =
        question
            "Does cancellation depend on starting at seven?"
            ( "No.", "The two fixed changes cancel for any mathematical integer." )
            ( "Yes.", "The two fixed changes cancel for any mathematical integer." )
    , labs = [ 31 ]
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "omega" )
    }


skill45 : Lesson
skill45 =
    { number = 45
    , slug = "rounding"
    , group = "Get the draft count right"
    , title = "Find a rounding error"
    , heading = "How to expose a rounding error by checking the intermediate sum"
    , needs = [ 44 ]
    , situation = "Your count proof passed, but an Elm app in the browser uses JavaScript numbers. Can the browser keep the exact sum at every step?"
    , need = "At very large sizes JavaScript can’t represent every consecutive integer. It rounds some results to a nearby number it can store."
    , walk = "Try adding and subtracting two, first at 7, then near the largest safe integer."
    , code = ""
    , explanation = "For the large input the exact sum ends in 993. The stored sum ends in 992. Subtract two from that rounded value and you end up one below where you started."
    , rule = "Check the **intermediate result**, the value between the two operations. The original and expected final counts both fit. The sum in the middle loses a unit."
    , guide =
        question
            "Start at `9007199254740991`. Add two, then subtract two. When does JavaScript first disagree with the exact calculation?"
            ( "At the addition.", "The expected sum and stored sum already differ." )
            ( "Only after comparing the final answers.", "Compare the second and third rows at the large input." )
    , solo =
        question
            "Why might testing `n + 2 - 2` at 7 and 50 miss a rounding bug?"
            ( "Those sums are exactly representable.", "Small whole numbers in this example fit comfortably." )
            ( "JavaScript uses a different algorithm for subtracting 2 from 7.", "Try the small starting value." )
    , review =
        question
            "Can the mathematically correct answer fit even though an intermediate sum loses precision?"
            ( "Yes.", "The middle of the calculation can need more precision than the end." )
            ( "No.", "The middle of the calculation can need more precision than the end." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill46 : Lesson
skill46 =
    { number = 46
    , slug = "targets"
    , group = "Get the draft count right"
    , title = "Check the browser rules"
    , heading = "How to check a proof using browser arithmetic"
    , needs = [ 45 ]
    , situation = "You’re about to ship the editor. The same counting rule worked on mathematical integers and failed on a large browser input."
    , need = "In elm-prove, a **target** chooses which arithmetic rules the checker uses. Choose `js` for an Elm app compiled to JavaScript."
    , walk = "Let’s run the same proof with three targets. Only the rules change."
    , code = """undo : Int -> Proof
undo n =
    claim (equal (n + 2 - 2) n) omega"""
    , explanation = "With mathematical integers, adding two and subtracting two cancels. With wrapping integers, going back reverses the wrap. With JavaScript numbers, subtracting two can’t restore a unit that was rounded away."
    , rule = "A bound on the starting count could protect the sum from rounding. To rely on that bound in the proof, you must also establish it for the inputs your app allows."
    , guide =
        question
            "Which target corresponds to an Elm app running as JavaScript?"
            ( "`js`", "The target has to agree with the program doing the calculation." )
            ( "`exact`", "The browser uses JavaScript numbers." )
    , solo =
        question
            "Does an unsuccessful JavaScript check always mean an actual rounding bug?"
            ( "No, it can also mean the checker lacks evidence about a bound.", "Look for a specific failing input or supply the missing bound." )
            ( "Yes, every failure gives a concrete input.", "Remember what an unfinished search means." )
    , review =
        question
            "Can wrapping preserve a cancellation identity?"
            ( "Yes, a step back can undo a step past the edge.", "Think of the two-digit counter going 99, 00, 99." )
            ( "No, wrapping always loses the starting value.", "Think of the two-digit counter going 99, 00, 99." )
    , labs = [ 32 ]
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "equal" )
    }


skill47 : Lesson
skill47 =
    { number = 47
    , slug = "count-stacks"
    , group = "Get the draft count right"
    , title = "Count the imported edits"
    , heading = "How to predict the new Undo count with induction"
    , needs = [ 27, 46 ]
    , situation = "After an import, the Undo menu should count all the recent edits plus all the older ones. You want this to hold even when either history is empty."
    , need = "Use induction on the first stack, the one `append` takes apart. You need to see how `size` changes when you add a title."
    , walk = "Let’s count two recent titles and three older ones, then work out what adding one more does."
    , code = """size saved =
    case saved of
        Empty ->
            0

        Push _ rest ->
            1 + size rest"""
    , explanation = "The claim is `size (append a b) = size a + size b`. If `a` is empty, both sides count `b`. Putting one more title on `a` adds exactly one to each side."
    , rule = "Induction gives the relationship for the smaller history. Arithmetic turns it into a count for the bigger one. We’re using mathematical integers here."
    , guide =
        question
            "To prove the count for `append a b`, why use induction on `a`?"
            ( "`append` takes apart its first input.", "The recursive call processes the rest of a." )
            ( "It must always be longer.", "Open the definition of append." )
    , solo =
        question
            "Both histories have three drafts. A broken import returns six copies of the newest draft. Which requirement still holds for that input?"
            ( "The count.", "A count ignores the actual drafts." )
            ( "The order and contents.", "Which observations can distinguish two lists of length six?" )
    , review =
        question
            "Is the empty case still needed if we understand adding one draft?"
            ( "Yes.", "The step needs a starting result." )
            ( "No.", "The step needs a starting result." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill48 : Lesson
skill48 =
    { number = 48
    , slug = "combine"
    , group = "Get the draft count right"
    , title = "Combine two proof steps"
    , heading = "How to finish the import count by combining two proof steps"
    , needs = [ 47 ]
    , situation = "You’re finishing the proof of `sizeAppend`. On one side you counted the joined stack. On the other you added the counts of the two inputs."
    , need = "Before arithmetic can finish, you need to replace the count of the smaller join using its proof. That’s a job for `rewrite`."
    , walk = "Let’s put a new edit `x` on `rest`. Call the imported history `b` and follow the sums."
    , code = """omega
    |> rewrite (sizeAppend rest b)"""
    , explanation = "The smaller proof lets you replace `size (append rest b)` with `size rest + size b`. Now both sides add the same three numbers in different groups."
    , rule = "The checker uses `rewrite` first and `omega` second. The pipe supplies `omega` as the finishing step. The lab shows the whole proof."
    , guide =
        question
            "Before we rewrite `size (append rest b)`, what does the arithmetic step still need to know?"
            ( "How many items the joined smaller stack contains.", "The arithmetic step needs a fact about what append does." )
            ( "The value of 1.", "Which expression contains the stack operation?" )
    , solo =
        question
            "Suppose an import duplicates an item. Which proof should catch the extra count?"
            ( "The size equality.", "A duplicate increases the count, even when the top stays the same." )
            ( "A proof that the top draft is unchanged.", "Which observation changes?" )
    , review =
        question
            "Why is `omega` first in the Elm pipe?"
            ( "It is the finishing step handed to rewrite.", "The plan wraps the finish in a replacement step." )
            ( "Arithmetic has to run before the replacement.", "The plan wraps the finish in a replacement step." )
    , labs = [ 44 ]
    , challenge = Just 44
    , source = Just ( "examples/stack/proofs/StackProofs.elm", "sizeAppend" )
    }
