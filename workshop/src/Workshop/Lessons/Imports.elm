module Workshop.Lessons.Imports exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill18, skill19, skill20, skill21, skill22, skill23, skill24, skill25, skill26, skill27, skill28 ]


skill18 : Lesson
skill18 =
    { number = 18
    , slug = "choose-an-instance"
    , group = "Load older drafts safely"
    , title = "Use a proof for one revision"
    , heading = "How to check a specific revision by specialising a proof"
    , needs = [ 17 ]
    , situation = "Your editor stores revision numbers. You want the Undo preview to show revision 7 as soon as you save it."
    , need = "A proof about every revision should cover 7 too. Choosing one particular value in a general proof is called **specialisation**."
    , walk = "Let’s name the general proof `top`. Then we’ll give it 7 as its first argument and leave the history open."
    , code = """top : a -> Stack a -> Proof
top x s =
    claim (equal (s |> push x |> peek) (Just x)) refl


revisionSeven s =
    top 7 s"""
    , explanation = "In `top`, the name `x` stands for whatever we saved. Replace it with 7 in both places. The result says that saving 7 above `s` makes `peek` return `Just 7`."
    , rule = "You chose the revision but left the history arbitrary. The result still covers every history. A theorem used to prove another result is often called a **lemma**."
    , guide =
        question
            "What is still free to vary in `top 7 s`?"
            ( "The old history.", "Only x has been fixed to 7." )
            ( "The newly saved number.", "Which argument still has a name?" )
    , solo =
        question
            "You need a fact about saving Blue on an empty stack. Which call supplies it?"
            ( "`top \"Blue\" Empty`", "Substituting Blue changes both occurrences of x." )
            ( "`top \"Red\" Empty`", "The chosen draft matters on both sides." )
    , review =
        question
            "If you have a proof for every stack, can you apply it to the empty one?"
            ( "Yes.", "Empty is one of the possible inputs." )
            ( "Only with an extra nonempty assumption.", "Empty is one of the possible inputs." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill19 : Lesson
skill19 =
    { number = 19
    , slug = "use-the-whole-fact"
    , group = "Load older drafts safely"
    , title = "Reuse a complete proof"
    , heading = "How to reuse a complete proof with `use`"
    , needs = [ 18 ]
    , situation = "The editor’s preview now has its own proof file. You need a proof about revision 7, and `top 7 s` already gives you exactly that result."
    , need = "The proof library’s `use` turns an existing proof into steps for a new claim. The entire claim must match."
    , walk = "Let’s check which revision appears on each side of `equal`."
    , code = """seven : Stack Int -> Proof
seven s =
    top 7 s
        |> use
        |> claim (equal (s |> push 7 |> peek) (Just 7))"""
    , explanation = "The call `top 7 s` establishes that putting 7 on top makes `peek` return `Just 7`. Read the last line. It asks for exactly that fact."
    , rule = "When the whole goal matches, you can reuse the proof directly. If it matches only part of the goal, you’ll need a different step."
    , guide =
        question
            "We need to prove that `s |> push 7 |> peek` returns `Just 7`. Why can we use `top 7 s`?"
            ( "Its conclusion matches the complete goal.", "Both sides of the equality match." )
            ( "It mentions the same stack type.", "Would a proof about removing a draft fit too?" )
    , solo =
        question
            "You must show that saving 8 gives `Just 8`. What needs changing?"
            ( "Both the goal and the argument to `top`.", "The proof you cite must concern 8 as well." )
            ( "Only the expected result.", "Compare every occurrence of the draft." )
    , review =
        question
            "Does a theorem about a preview establish that Undo saves the older history?"
            ( "No.", "Reading and removing a draft ask different questions." )
            ( "Yes.", "Reading and removing a draft ask different questions." )
    , labs = [ 14 ]
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "use" )
    }


skill20 : Lesson
skill20 =
    { number = 20
    , slug = "replace-inside"
    , group = "Load older drafts safely"
    , title = "Replace part of a result"
    , heading = "How to prove a larger result by replacing equal parts"
    , needs = [ 19 ]
    , situation = "You’re building the Undo preview. The view needs both the title to show and the original history. Your existing proof only describes the title."
    , need = "When two values are equal, you can replace one with the other inside a pair. The other half stays put."
    , walk = "Let’s find the part of `preview` that matches our earlier proof `top x s`."
    , code = """preview x s =
    ( s |> push x |> peek, s )"""
    , explanation = "Our earlier proof says the first part of the pair equals `Just x`. Substituting that gives us `( Just x, s )`, exactly what the view needs."
    , rule = "The same reasoning works inside a pure Elm function. Giving it equal inputs produces equal results."
    , guide =
        question
            "In `( s |> push x |> peek, s )`, which part does the proof about `peek` let you replace?"
            ( "The first slot.", "The earlier equality describes the preview." )
            ( "The old history in the second slot.", "What expression is on its left?" )
    , solo =
        question
            "If `a = b`, which change is justified in `( a, c )`?"
            ( "`( b, c )`", "We have no equality about c." )
            ( "`( b, b )`", "Keep every other part unchanged." )
    , review =
        question
            "Does an equality for `x` and `y` let you replace `Just x` with `Just y`?"
            ( "Yes.", "The surrounding constructor stays the same." )
            ( "No.", "The surrounding constructor stays the same." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill21 : Lesson
skill21 =
    { number = 21
    , slug = "read-rewrite"
    , group = "Load older drafts safely"
    , title = "Write a rewrite step"
    , heading = "How to check the preview pair by rewriting one expression"
    , needs = [ 20 ]
    , situation = "You’ve worked out the preview pair on paper. You want the checker to follow that same substitution."
    , need = "The proof library calls this step `rewrite`. Give it an equality and tell it how to finish after making the replacement."
    , walk = "We’ll replace the preview call using `top x s`. The two pairs will then match, so `refl` can finish."
    , code = """refl
    |> rewrite (top x s)"""
    , explanation = "Read the pipe as Elm code. `refl` supplies the last argument to `rewrite`. That argument says what to do after the replacement."
    , rule = "The checker first replaces the matching expression with `Just x`. Then it uses `refl` on the identical pairs."
    , guide =
        question
            "When the checker runs `refl |> rewrite (top x s)`, what does it do first?"
            ( "Replace the preview using `top x s`.", "The replacement receives the finishing step as an argument." )
            ( "Check the original pairs with `refl`.", "The order of building a plan can differ from the order of using it." )
    , solo =
        question
            "You have `fix s` proving that cleaning s gives s. Which step replaces the cleaning call, then finishes?"
            ( "`refl |> rewrite (fix s)`", "The larger goal still needs its final check after replacement." )
            ( "`fix s |> use`", "The earlier proof only covers a part of this goal." )
    , review =
        question
            "Which step follows the replacement in `refl |> rewrite fact`?"
            ( "`refl`", "The piped argument is the remaining plan." )
            ( "Another automatic replacement.", "The piped argument is the remaining plan." )
    , labs = [ 15 ]
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "rewrite" )
    }


skill22 : Lesson
skill22 =
    { number = 22
    , slug = "split-the-cases"
    , group = "Load older drafts safely"
    , title = "Prove each branch"
    , heading = "How to prove a switch works by splitting it into cases"
    , needs = [ 17 ]
    , situation = "You replaced the preview Boolean with `Off` and `On`. You still need to show that clicking twice restores the starting setting."
    , need = "With an unknown switch, Elm can’t choose a branch. A **proof by cases** gives each possible starting value its own proof."
    , walk = "Let’s follow `toggle` twice from Off, then twice from On."
    , code = """type Switch
    = Off
    | On


toggle switch =
    case switch of
        Off ->
            On

        On ->
            Off"""
    , explanation = "From Off, you go to On and back to Off. From On, you go to Off and back to On. The type has no other starting value."
    , rule = "In the proof file, match on the switch and use `refl` in each branch. The checker needs a proof for every branch."
    , guide =
        question
            "Why can the checker stop after two branches?"
            ( "There is no third constructor.", "The type lists every possible shape." )
            ( "The second click always wins.", "Imagine adding an Auto setting." )
    , solo =
        question
            "You add a `ReadOnly` mode. What must a proof by cases now cover?"
            ( "The new mode as well as the old two.", "The old proof did not consider ReadOnly." )
            ( "Only the old inputs, because their behaviour is unchanged.", "Can a user now start in a different mode?" )
    , review =
        question
            "Can you select a branch of `toggle s` from the type alone?"
            ( "No. Either constructor could be present.", "You need to consider each shape." )
            ( "Yes. Use the first branch.", "You need to consider each shape." )
    , labs = [ 16 ]
    , challenge = Nothing
    , source = Just ( "src/Prover/Goal.elm", "extractCaseGoal" )
    }


skill23 : Lesson
skill23 =
    { number = 23
    , slug = "join-stacks"
    , group = "Load older drafts safely"
    , title = "Join two histories"
    , heading = "How to preserve edit order with a recursive merge"
    , needs = [ 22 ]
    , situation = "You’re loading yesterday’s saved titles under today’s edits. Undo should still reach today’s newest title first."
    , need = "The project’s `append` keeps the newest title aside while it joins the rest. A function calling itself on a smaller input is an example of **recursion**."
    , walk = "Today you saved Idea and then Draft. Yesterday you saved Notes. Let’s trace the join."
    , code = """append recent older =
    case recent of
        Empty ->
            older

        Push x rest ->
            append rest older |> Push x"""
    , explanation = "Set Draft aside, then Idea. With no recent titles left, return yesterday’s Notes. Put Idea back, then Draft. The order survives."
    , rule = "Each call takes one title off `recent`. If you want to prove a rule about `append`, follow that same shrinking input."
    , guide =
        question
            "In `append recent older`, the next call is `append rest older`. Which argument gets smaller?"
            ( "`recent` becomes `rest`.", "The pattern has already separated x." )
            ( "`older` loses its newest draft.", "Look at the second argument in both calls." )
    , solo =
        question
            "Today’s history is empty. Yesterday’s holds Notes. What should the import return?"
            ( "The history containing Notes.", "The empty branch returns yesterday’s history unchanged." )
            ( "An empty history.", "Which history was empty?" )
    , review =
        question
            "Where does the newest recent draft go?"
            ( "On top of the joined history.", "Push puts it back after the smaller call." )
            ( "At the bottom.", "Push puts it back after the smaller call." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill24 : Lesson
skill24 =
    { number = 24
    , slug = "start-at-empty"
    , group = "Load older drafts safely"
    , title = "Prove the empty case"
    , heading = "How to start a recursive proof with the empty case"
    , needs = [ 23 ]
    , situation = "Loading an empty backup should leave today’s history alone. You want to prove that for any number of edits."
    , need = "Start where the function stops calling itself. This is the **base case**, the first result you can establish directly."
    , walk = "Let’s start with no edits today and an empty backup. Which branch of `append` runs?"
    , code = "append Empty Empty"
    , explanation = "The first argument is `Empty`, so `append` returns its second argument. That’s `Empty` too, exactly what we started with."
    , rule = "We’ve shown that loading an empty backup preserves a history of length zero. We still need to show what happens when a title sits on top."
    , guide =
        question
            "Which branch of `append` handles `append Empty Empty`?"
            ( "The `Empty` branch.", "The first argument chooses the branch." )
            ( "The `Push` branch.", "What is the outer constructor?" )
    , solo =
        question
            "For a function recursing down a list, which input is the natural starting case?"
            ( "`[]`", "The empty list has no smaller tail to process." )
            ( "A list of one item.", "Look for the branch without a recursive call." )
    , review =
        question
            "Does the base case alone prove that loading nothing preserves a 20-edit history?"
            ( "No.", "The nonempty case still needs work." )
            ( "Yes.", "The nonempty case still needs work." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/src/Stack.elm", "append" )
    }


skill25 : Lesson
skill25 =
    { number = 25
    , slug = "one-more-plate"
    , group = "Load older drafts safely"
    , title = "Prove the next case"
    , heading = "How to extend a proof by one edit"
    , needs = [ 24, 21 ]
    , situation = "You want to show that adding a title won’t break the empty-import rule. Call that title `x` and everything below it `rest`."
    , need = "Suppose the rule holds for the smaller history `rest`. Now we need to show it holds for `Push x rest`."
    , walk = "Let’s open `append` once and find where the smaller history appears."
    , code = "append (Push x rest) Empty"
    , explanation = "The recursive call is `append rest Empty`. Under our assumption, its result is `rest`. Now put `x` back on top. You get the exact stack you started with."
    , rule = "This is the **induction step**. It says that if the rule holds for the smaller history, adding one more title preserves the rule. We still need the base case to get started."
    , guide =
        question
            "To show `append (Push x rest) Empty = Push x rest`, which equality can we assume about the smaller stack?"
            ( "`append rest Empty = rest`", "The recursive call uses rest." )
            ( "The very claim about `Push x rest` we’re trying to show.", "Which call remains after opening append?" )
    , solo =
        question
            "If keeping 20 edits is established and this step works for any draft, what follows immediately?"
            ( "It works for 21 edits.", "The new draft’s contents never enter the argument." )
            ( "It only works for 20 edits with a particular title.", "Did we inspect x at any point?" )
    , review =
        question
            "Why is the smaller result useful inside `Push x`?"
            ( "We can replace an equal part inside a larger expression.", "The stack stores both pieces." )
            ( "Push ignores the rest.", "The stack stores both pieces." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/proofs/StackProofs.elm", "appendEmpty" )
    }


skill26 : Lesson
skill26 =
    { number = 26
    , slug = "induction-reaches-all"
    , group = "Load older drafts safely"
    , title = "Cover every length"
    , heading = "How to cover every history length with induction"
    , needs = [ 25 ]
    , situation = "You want a guarantee that still holds after a million edits. You have an empty case and a way to extend a result by one edit. Why is that enough?"
    , need = "**Induction** combines the two. Start with the empty case and use the step once for every title in the history."
    , walk = "Let’s build a few histories. Notice that adding each title uses the same step."
    , code = ""
    , explanation = "Every finite stack is built from `Empty` by putting drafts on top. The start and the step cover those exact two ways of making a stack."
    , rule = "This is **structural induction**. The result for the smaller piece that you use in the step is the **induction hypothesis**. It’s justified because repeatedly taking the smaller piece reaches the base case."
    , guide =
        question
            "What keeps the argument from going in circles?"
            ( "We only rely on a strictly smaller history, ending at Empty.", "Each dependency removes one constructor." )
            ( "We checked the first few lengths.", "Can you keep removing drafts from a finite stack forever?" )
    , solo =
        question
            "You prove the empty case and a step that adds two edits at a time. What is missing?"
            ( "A way to cover odd lengths.", "Starting at zero and adding two can never reach one." )
            ( "A test at length 100.", "Write the first four lengths you can reach." )
    , review =
        question
            "What is the induction hypothesis for `Push x rest`?"
            ( "The claim about `rest`.", "The smaller piece already has a justified result." )
            ( "The claim about the entire new stack.", "The smaller piece already has a justified result." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill27 : Lesson
skill27 =
    { number = 27
    , slug = "ask-for-induction"
    , group = "Load older drafts safely"
    , title = "Check an induction proof"
    , heading = "How to catch an import bug with an induction proof"
    , needs = [ 26 ]
    , situation = "The next time you change `append`, you want elm-prove to check that importing an empty backup still keeps all your edits."
    , need = "The proof step `induct s` asks the prover to try the empty case and the one-more-title step for the stack `s`."
    , walk = "Let’s use it on the first argument of `append`, the one that gets smaller."
    , code = """appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (append s Empty) s) (induct s)"""
    , explanation = "For `Empty`, the result follows directly. For `Push x rest`, the proof can reuse the smaller result about `rest`. Those are the two cases we just worked through."
    , rule = "Choose the argument that gets smaller in the recursive call. Open **Elm lab** to see the same proof with an explicit `case`."
    , guide =
        question
            "When proving `append s Empty = s`, why use `induct s`?"
            ( "The function takes apart its first argument.", "The first argument gets smaller at each call." )
            ( "The second argument contains the saved drafts.", "Which input appears after `case`?" )
    , solo =
        question
            "You want to join morning, afternoon and evening edits in two different groupings. Which stack does `append a b` inspect first?"
            ( "`a`", "The definition looks at its left argument." )
            ( "`b`", "Open append one step." )
    , review =
        question
            "Does using `induct s` skip the empty case?"
            ( "No.", "The base still has to be proved." )
            ( "Yes.", "The base still has to be proved." )
    , labs = [ 19 ]
    , challenge = Just 19
    , source = Just ( "examples/stack/proofs/StackProofs.elm", "appendEmpty" )
    }


skill28 : Lesson
skill28 =
    { number = 28
    , slug = "reuse-the-stack-proof"
    , group = "Load older drafts safely"
    , title = "Keep the preview unchanged"
    , heading = "How to protect the preview by reusing the import proof"
    , needs = [ 27 ]
    , situation = "After importing an empty backup, the preview should still offer the same title. You’ve just proved something stronger. The entire history stays the same."
    , need = "Since `peek` is a pure function, it gives the same answer for equal histories. That lets you use the import result inside the preview."
    , walk = "Let’s find the argument of `peek` and replace it with `s`."
    , code = """sameTop : Stack a -> Proof
sameTop s =
    refl
        |> rewrite (appendEmpty s)
        |> claim (equal (append s Empty |> peek) (peek s))"""
    , explanation = "The proof `appendEmpty s` lets `rewrite` replace `append s Empty` with `s`. Both sides now read `peek s`, so `refl` finishes."
    , rule = "The stronger proof saved us a second induction. The reverse would fail. Two previews can agree while the older titles differ."
    , guide =
        question
            "When we use `appendEmpty s` on `append s Empty |> peek`, which part can we replace?"
            ( "`append s Empty`", "The proof describes the history passed to peek." )
            ( "The function `peek`", "Read the two sides of appendEmpty." )
    , solo =
        question
            "Your new goal compares `pop` before and after the same import. Which fact can you reuse?"
            ( "`appendEmpty s`", "Equal stacks give the same pop result as well." )
            ( "Only a fact that two previews match.", "Can two stacks show the same preview but have different histories?" )
    , review =
        question
            "Can equal previews alone establish equal histories?"
            ( "No.", "Two histories can both start with Draft and differ underneath." )
            ( "Yes.", "Two histories can both start with Draft and differ underneath." )
    , labs = [ 20 ]
    , challenge = Just 20
    , source = Just ( "library/src/Proof.elm", "rewrite" )
    }
