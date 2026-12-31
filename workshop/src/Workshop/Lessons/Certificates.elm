module Workshop.Lessons.Certificates exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill56, skill57, skill58, skill59, skill60, skill61, skill62, skill63, skill64, skill65 ]


skill56 : Lesson
skill56 =
    { number = 56
    , slug = "proof-as-a-list"
    , group = "Check a saved proof"
    , title = "Save a checkable proof"
    , heading = "How to reuse a proof by saving its steps"
    , needs = [ 55, 17 ]
    , situation = "Your build spent time finding a proof. Tomorrow’s build should be able to check the result without repeating the search. What information should it save?"
    , need = "The project saves the goal and the successful instructions together. This record is a **certificate**. Each instruction is called a **node**."
    , walk = "Let’s save a proof that any integer equals itself. The first instruction gets line number zero."
    , code = """same : Int -> Proof
same x =
    claim (equal x x) refl"""
    , explanation = "The first instruction, `NRefl`, asks for a proof that `x` equals itself. The next one, `NForAllIntro`, uses that line to say the result holds for every integer `x`."
    , rule = "A certificate gives the checker something it can inspect. The checker can apply the rules again without knowing which failed attempts came before the successful one."
    , guide =
        question
            "Line 0 establishes `x = x`. Line 1 extends that fact to every integer. Which line must line 1 refer to?"
            ( "Line 0.", "The new instruction builds on the equality already checked." )
            ( "A future line 2.", "Which line established x equals itself?" )
    , solo =
        question
            "Someone sends only the word “passed”. Can you independently check the steps?"
            ( "No. You need the goal and evidence.", "A verdict has no steps you can inspect." )
            ( "Yes. The search ran yesterday.", "What could you replay?" )
    , review =
        question
            "Must you record all the search’s wrong guesses?"
            ( "No, keep the successful argument.", "The checker verifies the argument that was found." )
            ( "Yes, every guess.", "The checker verifies the argument that was found." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Check.elm", "Certificate" )
    }


skill57 : Lesson
skill57 =
    { number = 57
    , slug = "meet-at-three"
    , group = "Check a saved proof"
    , title = "Join two calculations"
    , heading = "How to prove two calculations agree by joining them at the answer"
    , needs = [ 50, 16 ]
    , situation = "Your draft counter reaches the same number two ways. The saved steps show what each side evaluates to. You still need a proof that the original expressions are equal."
    , need = "To join two equalities, the right side of one must match the left side of the next. You can reverse an equality to line them up."
    , walk = "Let’s compare `1 + 2` with `6 // 2`. Each gives 3."
    , code = ""
    , explanation = "Keep `1 + 2 = 3`. Read the second result backwards as `3 = 6 // 2`. Now we can join at the shared 3."
    , rule = "Reversing an equality is called **symmetry**. The checker names this rule `RSym`. It then uses `RTrans`, its name for transitivity, to join the two equalities."
    , guide =
        question
            "You have `1 + 2 = 3` and `6 // 2 = 3`. Why reverse the second equality before joining them?"
            ( "To put the two 3s next to each other.", "The matching middle values let us join the two lines." )
            ( "To make subtraction work.", "Which direction does the joining rule need?" )
    , solo =
        question
            "You have `a = c` and `b = c`. Which fact lets you reach `a = b`?"
            ( "`c = b`", "Symmetry turns the second fact around." )
            ( "`a = a`", "Look for the c that should start the next line." )
    , review =
        question
            "Can two calculations that reach different numbers be joined at a common answer?"
            ( "No.", "The rule requires a shared expression." )
            ( "Yes.", "The rule requires a shared expression." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Check.elm", "computeExpansion" )
    }


skill58 : Lesson
skill58 =
    { number = 58
    , slug = "three-small-steps"
    , group = "Check a saved proof"
    , title = "Replay three calculations"
    , heading = "How to check the preview proof by replaying its calculation"
    , needs = [ 56, 57 ]
    , situation = "The saved proof says the preview returns the title just added. You want to know whether the three calculation steps it requested can get us there."
    , need = "Follow the definitions in order. Opening a function and selecting a branch of a `case` are separate steps."
    , walk = "Let’s start with `s |> push x |> peek`. The expected result on the other side is `Just x`."
    , code = """push x s =
    Push x s


peek saved =
    case saved of
        Empty ->
            Nothing

        Push x _ ->
            Just x"""
    , explanation = "Open `push` to see the constructor. Open `peek` to see its `case`. Select the matching `Push` branch. We’ve reached `Just x` without inspecting `s`."
    , rule = "The instruction `NCompute 3 0 left right` allows three calculation steps on the left and zero on the right. The checker has to do the work and compare the results."
    , guide =
        question
            "`NCompute 3 0` compares `s |> push x |> peek` with `Just x`. Why allow zero steps on the right?"
            ( "The right side is already the result.", "The checker still compares it to the outcome on the left." )
            ( "The right side is ignored.", "Is there a function call left to open there?" )
    , solo =
        question
            "When evaluating `Push x s |> peek`, what if the saved proof selects the `Empty` branch?"
            ( "It conflicts with the visible Push constructor.", "The pattern match is determined by the value." )
            ( "Either branch is acceptable.", "Which constructor did step one produce?" )
    , review =
        question
            "Can the checker just trust the instruction’s claimed answer?"
            ( "No, it must check the calculation.", "A count alone says nothing about the result." )
            ( "Yes, the number of steps is enough.", "A count alone says nothing about the result." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Check.elm", "computeExpansion" )
    }


skill59 : Lesson
skill59 =
    { number = 59
    , slug = "count-the-steps"
    , group = "Check a saved proof"
    , title = "Account for every rule"
    , heading = "How to explain a proof report by counting the checks behind each step"
    , needs = [ 58 ]
    , situation = "Your preview proof has three saved instructions. The checker reports twelve rule applications. Where do the other nine come from?"
    , need = "One saved instruction can ask for several checks. The full sequence of individual checks is called a **trace**."
    , walk = "Let’s count the work needed to calculate the two sides, join them and cover both inputs."
    , code = ""
    , explanation = "The calculation uses ten rules. Two start the chains, six perform the three steps and connect each result to the last one, and two join the sides. The remaining two rules cover every history and title."
    , rule = "Run the preview proof in **Elm lab**. Compare the number of saved instructions with the number of rule applications the checker reports."
    , guide =
        question
            "The checker used six rules for three calculation steps. What did it check?"
            ( "Three calculations and three joins.", "Each calculation needs a link to the start." )
            ( "Six different example inputs.", "How many rules does one calculation contribute?" )
    , solo =
        question
            "If a calculation needs one extra step and a join, how many rules does that add?"
            ( "Two.", "There would be one calculation and one link back." )
            ( "One.", "Count both operations." )
    , review =
        question
            "Does a shorter certificate always mean fewer rules to check?"
            ( "No.", "A single instruction can request a long calculation." )
            ( "Yes.", "A single instruction can request a long calculation." )
    , labs = [ 42 ]
    , challenge = Nothing
    , source = Just ( "src/Prover/Check.elm", "computeExpansion" )
    }


skill60 : Lesson
skill60 =
    { number = 60
    , slug = "make-a-theorem"
    , group = "Check a saved proof"
    , title = "Find the kernel"
    , heading = "How to find the kernel by tracing one proof step"
    , needs = [ 59 ]
    , situation = "The proof search asks to join two equalities whose middle terms differ. You need to know what stops it from reporting success."
    , need = "The **kernel** is the part of the checker that enforces the proof rules. In this project, `Spec.step` applies one rule to results the kernel has already checked."
    , walk = "Let’s ask for a join with `RTrans`. Here `env` tells the checker which program and rules we’re working with."
    , code = """join env first second =
    [ first, second ]
        |> Spec.step env RTrans"""
    , explanation = "Matching middle terms give us a theorem. A mismatch gives us `Nothing`. The search can request this step, but the kernel decides whether it succeeds."
    , rule = "`Prover.Spec` exposes the `Theorem` type and keeps its constructor private. Other modules can pass around a checked theorem. They have to go through the kernel to create one."
    , guide =
        question
            "`Prover.Spec` keeps the constructor of `Theorem` private. What does that prevent?"
            ( "Other modules constructing a theorem directly.", "Requests still have to pass the rule checks." )
            ( "Other modules asking for a proof.", "Can you call a function without accessing the constructors of its result?" )
    , solo =
        question
            "A search returns two genuine facts with mismatched middle expressions. Should the join succeed?"
            ( "No, the rule itself must apply.", "True premises can still be combined incorrectly." )
            ( "Yes, the inputs were both checked.", "Check the middle expressions." )
    , review =
        question
            "What does `Nothing` mean for this join?"
            ( "The requested move failed.", "Another argument might still work." )
            ( "The original goal has been disproved.", "Another argument might still work." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Spec.elm", "step" )
    }


skill61 : Lesson
skill61 =
    { number = 61
    , slug = "track-a-condition"
    , group = "Check a saved proof"
    , title = "Track an assumption"
    , heading = "How to prevent a false conclusion by tracking assumptions"
    , needs = [ 60, 31 ]
    , situation = "A proof says the revision number is positive because it’s 7. You don’t want someone using that argument to claim that revision zero is positive."
    , need = "You need a record of which fact the proof depends on. The checker calls the instruction for recording an assumption `NAssume`."
    , walk = "Given “x is 7”, we can show “x is positive”. We’ll write `⊢` for “we can show”."
    , code = """positive : Int -> Proof
positive x =
    claim (equal (x > 0) True) auto
        |> when (x == 7)"""
    , explanation = "Read this out loud as “Given that x is 7, we can show that x is positive.” The word “given” matters. We relied on that fact to reach the result."
    , rule = "In `x = 7 ⊢ x > 0` the assumption goes on the left. The result we’ve established goes on the right."
    , guide =
        question
            "Read `x = 7 ⊢ x > 0` as “given … we can show …”. Which fact did the proof assume?"
            ( "`x = 7`", "We used the first fact to justify the second." )
            ( "`x > 0`", "Read the left side of the separator." )
    , solo =
        question
            "Given `x > 5 ⊢ x > 2`, which fact did we establish?"
            ( "`x > 2`", "The right side is the result." )
            ( "`x > 5`", "Say the left side after the word “given”." )
    , review =
        question
            "Can the positivity conclusion be used for any x without its condition?"
            ( "No.", "Zero gives a counterexample." )
            ( "Yes.", "Zero gives a counterexample." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill62 : Lesson
skill62 =
    { number = 62
    , slug = "read-an-if"
    , group = "Check a saved proof"
    , title = "Read an “if” statement"
    , heading = "How to share a conditional result by writing the “if” explicitly"
    , needs = [ 61 ]
    , situation = "A teammate wants to use your revision proof without knowing the revision number yet. How can you share a result that still depends on a condition?"
    , need = "Keep the condition in the statement. “If x is 7, then x is positive” lets the reader see exactly when the result applies."
    , walk = "Read `⇒` as “if the left side holds, the right side follows”. Let’s try 7, 3 and 0."
    , code = ""
    , explanation = "Only 7 meets the condition. Zero can’t break this rule because zero isn’t 7. The rule also leaves room for other positive numbers, such as 3."
    , rule = "Read `x = 7 ⇒ x > 0` as “If x is 7, then x is positive.” The proof library calls this `implies`."
    , guide =
        question
            "The claim says “if `x = 7`, then `x > 0`”. Is `x = 0` a counterexample?"
            ( "No, it misses the condition.", "Only an input meeting the condition can break the claim." )
            ( "Yes, zero is not positive.", "Does zero equal seven?" )
    , solo =
        question
            "Someone reads it backwards as “every positive number equals 7”. Which value refutes that?"
            ( "3.", "Three is positive but different from seven." )
            ( "7.", "Pick a value satisfying the reversed condition." )
    , review =
        question
            "In `p ⇒ q`, what would make the whole claim false?"
            ( "p holds and q fails.", "A broken promise needs the condition to hold." )
            ( "p fails and q holds.", "A broken promise needs the condition to hold." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill63 : Lesson
skill63 =
    { number = 63
    , slug = "discharge-a-condition"
    , group = "Check a saved proof"
    , title = "Move an assumption into the result"
    , heading = "How to share a proof by discharging an assumption"
    , needs = [ 62 ]
    , situation = "You’ve established that x is positive while assuming x is 7. You want to pass the result to a caller who hasn’t made that assumption."
    , need = "Make the condition part of the claim itself. This is called **discharging an assumption**."
    , walk = "Here `⊢` means “we can show” and `⇒` means “if … then”. Watch where `x = 7` goes."
    , code = ""
    , explanation = "At first, `x = 7` is a fact we rely on. Afterwards, it’s the “if” part of the claim. The empty space before `⊢` means we no longer need that fact from the caller."
    , rule = "The instruction `NDischarge p i` moves condition `p` into the result from line `i`. We still need to say which values the name `x` covers."
    , guide =
        question
            "When we turn `x = 7 ⊢ x > 0` into a statement we can share on its own, where does `x = 7` go?"
            ( "Into the result as the “if” part.", "The final claim still contains x = 7." )
            ( "It vanished.", "Read both rows out loud." )
    , solo =
        question
            "You proved `hasDraft ⊢ canUndo`. What can you now share without borrowing that fact?"
            ( "`hasDraft ⇒ canUndo`", "The condition travels with the conclusion." )
            ( "`canUndo` unconditionally.", "What happens when the history is empty?" )
    , review =
        question
            "Can you simply erase the assumption and keep the bare result?"
            ( "No.", "That would turn a conditional argument into an unconditional one." )
            ( "Yes.", "That would turn a conditional argument into an unconditional one." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Elaborate.elm", "elaborateProofExpr" )
    }


skill64 : Lesson
skill64 =
    { number = 64
    , slug = "finish-the-right-proof"
    , group = "Check a saved proof"
    , title = "Check the final answer"
    , heading = "How to catch a wrong proof by checking its conclusion"
    , needs = [ 63 ]
    , situation = "You asked for an equality about every revision. Someone sends you a perfectly good proof about revision 7. Should the checker accept it?"
    , need = "You need the exact claim you asked for. A **closed proof** accounts for every local name and assumption, so no missing information has to come from the caller."
    , walk = "Let’s compare three possible answers. Read `∀` as “for every”."
    , code = ""
    , explanation = "The first answer covers only 7. The next one leaves `x` unexplained. The last one says exactly which inputs `x` represents, and matches the requested equality."
    , rule = "`Spec.closed` checks for leftover assumptions and local inputs, compares the conclusion to the requested goal and checks that the formula is allowed."
    , guide =
        question
            "What’s missing from the row that just says `x = x`?"
            ( "The part that binds x as any integer.", "The request asks for every integer." )
            ( "A particular integer like 7.", "Who gets to choose x?" )
    , solo =
        question
            "A proof closes every local name but ends in a different equation. Should the project accept it for this request?"
            ( "No.", "Closing a proof and matching the goal are separate checks." )
            ( "Yes.", "Read the question next to the last line." )
    , review =
        question
            "If a proof still depends on a private assumption, is it closed?"
            ( "No.", "The checker must account for all borrowed facts." )
            ( "Yes.", "The checker must account for all borrowed facts." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Spec.elm", "closed" )
    }


skill65 : Lesson
skill65 =
    { number = 65
    , slug = "replay-a-proof"
    , group = "Check a saved proof"
    , title = "Replay a saved proof"
    , heading = "How to check an old proof against new code by replaying it"
    , needs = [ 64 ]
    , situation = "Yesterday the preview proof passed. Today the suggested steps have been replaced with `todo`. You still have yesterday’s certificate. Is that enough?"
    , need = "**Replay** means asking the checker to run the saved steps against the current source. The goal has to match and the steps still have to work."
    , walk = "Let’s keep the same claim about the preview, then try changing the claim itself."
    , code = """onTop : a -> Stack a -> Proof
onTop x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        todo"""
    , explanation = "A new search stops at `todo`. The saved certificate already contains the steps, so the checker can still verify them against the same question and code."
    , rule = "In the lab, change the suggested steps and replay the original proof. Then change the goal and replay again. The certificate only answers the question it records."
    , guide =
        question
            "What can replay reuse?"
            ( "The successful proof instructions.", "The checker runs the instructions again." )
            ( "The earlier verdict alone.", "What could you independently verify?" )
    , solo =
        question
            "You change the goal to another true equality. Does that make the original certificate suitable for it?"
            ( "No, its conclusion must still match.", "The new equality needs matching evidence." )
            ( "Yes, all true equalities share a proof.", "What question did yesterday’s steps answer?" )
    , review =
        question
            "Can replay work when new proof search is disabled?"
            ( "Yes, with an appropriate certificate.", "The reasoning was already recorded." )
            ( "No.", "The reasoning was already recorded." )
    , labs = [ 42 ]
    , challenge = Nothing
    , source = Just ( "src/Prover/Verification.elm", "verifyObligation" )
    }
