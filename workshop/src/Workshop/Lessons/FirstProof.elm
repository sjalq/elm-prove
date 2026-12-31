module Workshop.Lessons.FirstProof exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill13, skill14, skill15, skill16, skill17 ]


skill13 : Lesson
skill13 =
    { number = 13
    , slug = "state-an-equality"
    , group = "Prove Undo works in Elm"
    , title = "Write an equality in Elm"
    , heading = "How to turn a test into a proof goal with `equal`"
    , needs = [ 12 ]
    , situation = "You want the checker to flag future edits that lose older titles."
    , need = "Give it two expressions. One describes what the code does. The other describes everything you expect back."
    , walk = "Let’s turn the comparison in our Elm test into a statement for elm-prove."
    , code = """test draft older =
    (older |> push draft |> pop)
        == Just ( draft, older )


statement draft older =
    equal
        (older |> push draft |> pop)
        (Just ( draft, older ))"""
    , explanation = "`==` runs a comparison and returns a `Bool`. The proof library’s `equal` describes an equality and returns a `Prop`, short for proposition."
    , rule = "`equal : a -> a -> Prop` takes expressions of the same type. The history appears on both sides because we want it back intact."
    , guide =
        question
            "After `older |> push draft |> pop`, which expected result would catch the loss of earlier titles?"
            ( "`Just ( draft, older )`", "The expected answer includes the original history." )
            ( "`Just ( draft, Empty )`", "What if the earlier history contains Idea?" )
    , solo =
        question
            "You want elm-prove to establish that a count stays the same. What would you give it?"
            ( "`equal after before`", "`equal` builds a claim of type `Prop`. The operator `==` returns a Boolean." )
            ( "`after == before`", "The checker needs a statement." )
    , review =
        question
            "Does writing `equal a b` prove the two values match?"
            ( "No, it only states the goal.", "Different values can share a type." )
            ( "Yes, if they have the same type.", "Different values can share a type." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "equal" )
    }


skill14 : Lesson
skill14 =
    { number = 14
    , slug = "read-a-claim"
    , group = "Prove Undo works in Elm"
    , title = "Read a proof declaration"
    , heading = "How to separate the goal from the proof with `claim`"
    , needs = [ 13 ]
    , situation = "You want to record a requirement in a proof file before you’ve worked out the proof."
    , need = "The library’s `claim` takes the **goal** you want proved and the steps you want the checker to try."
    , walk = "Let’s ask for the simplest equality. Use `todo` to leave the steps open."
    , code = """same : String -> Proof
same draft =
    claim (equal draft draft) todo"""
    , explanation = "`equal draft draft` is our goal. The value `todo` occupies the place where the proof steps will go."
    , rule = "The type `Prop -> Steps -> Proof` lets Elm compile this declaration. Running **elm-prove** checks whether the steps actually prove the goal."
    , guide =
        question
            "In `claim (equal draft draft) todo`, what is the goal?"
            ( "`equal draft draft`", "The equality is what the checker has to establish." )
            ( "`todo`", "The second argument describes how." )
    , solo =
        question
            "Changing `todo` to a successful proof step would change which part?"
            ( "The reason we believe the claim.", "The input and the equality remain exactly the same." )
            ( "The inputs covered by the claim.", "Look for the part that stays untouched." )
    , review =
        question
            "Can the Elm compiler accept a declaration with `todo`?"
            ( "Yes, its types fit.", "The separate verifier checks the reasoning." )
            ( "No, it must prove the equality.", "The separate verifier checks the reasoning." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "claim" )
    }


skill15 : Lesson
skill15 =
    { number = 15
    , slug = "same-on-both-sides"
    , group = "Prove Undo works in Elm"
    , title = "Finish matching sides"
    , heading = "How to finish an equality proof when both sides match"
    , needs = [ 14 ]
    , situation = "Both sides of the Undo proof will eventually look identical. How can you finish without knowing the inputs?"
    , need = "A value equals itself. That fact is called **reflexivity**. The proof library shortens it to `refl`."
    , walk = "Let’s try `refl` on an unknown revision number `x`."
    , code = """same : Int -> Proof
same x =
    claim (equal x x) refl"""
    , explanation = "Pick 7 and you compare 7 with 7. Pick 42 and you compare 42 with 42. Both copies of `x` refer to the same choice."
    , rule = "This works for a whole stack too. Whatever `s` contains, `equal s s` follows by `refl`."
    , guide =
        question
            "Why does `refl` prove `equal x x` even when we leave `x` unknown?"
            ( "Both sides refer to one value.", "The exact choice never matters for comparing it to itself." )
            ( "All integers have the same value.", "Could the second x mean a different number?" )
    , solo =
        question
            "For arbitrary histories `s` and `t`, which goal can you finish immediately with `refl`?"
            ( "`equal s s`", "Two histories of the same type could contain different drafts." )
            ( "`equal s t`", "Do we know that s and t are the same history?" )
    , review =
        question
            "What does the name `refl` stand for?"
            ( "Reflexivity, a value equals itself.", "There is only one value in the basic rule." )
            ( "Reversing the two sides of an equality.", "There is only one value in the basic rule." )
    , labs = [ 9 ]
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "refl" )
    }


skill16 : Lesson
skill16 =
    { number = 16
    , slug = "calculate-to-a-match"
    , group = "Prove Undo works in Elm"
    , title = "Prove Undo keeps every edit"
    , heading = "How to prove Undo keeps every edit by reducing both sides"
    , needs = [ 15 ]
    , situation = "You need to know every earlier title survives Undo. Checking only what appears on screen let the bug through."
    , need = "Compare the entire result. Working out calls from their definitions is called **reduction**."
    , walk = "Let’s save any title `x` above any history `s` and take it off. We expect `Just ( x, s )`."
    , code = """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        refl"""
    , explanation = "Here `refl` works out `push` and `pop` before comparing the two sides. Both become `Just ( x, s )`."
    , rule = "The proof covers these two stack functions for every title and history. The editor must still keep the history they return."
    , guide =
        question
            "The history `s` contains Idea. We save Draft, then pop it. What about `Just ( \"Draft\", s )` tells us we kept Idea?"
            ( "The very same `s` comes back.", "The second slot preserves the whole stack we started with." )
            ( "The result is a `Just`.", "The faulty version also returns a Just." )
    , solo =
        question
            "The editor ignores the history returned by `pop`. Would that make the proof about `push` and `pop` fail?"
            ( "No. We need to check the calling code too.", "The two stack functions can be correct even when their caller discards a result." )
            ( "Yes. It proves the whole editor.", "Which functions appear in the claim?" )
    , review =
        question
            "How can `refl` compare two expressions that start out different?"
            ( "It can calculate using definitions first.", "Both sides must still arrive at the same expression." )
            ( "It assumes the desired answer.", "Both sides must still arrive at the same expression." )
    , labs = [ 12 ]
    , challenge = Just 12
    , source = Just ( "examples/stack/proofs/StackProofs.elm", "roundTrip" )
    }


skill17 : Lesson
skill17 =
    { number = 17
    , slug = "try-a-tactic"
    , group = "Prove Undo works in Elm"
    , title = "Diagnose an unfinished proof"
    , heading = "How to diagnose a failed proof by changing one step"
    , needs = [ 16 ]
    , situation = "The checker couldn’t prove the Undo claim. Is the code broken?"
    , need = "Try a different proof step without changing the code or the claim."
    , walk = "Let’s use `compute 0` to allow no calculation, then try `refl`."
    , code = """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        (compute 0)"""
    , explanation = "`compute 0` leaves the two calls unopened. `refl` works them out. These strategies are called **tactics**. The tactic `auto` searches for useful steps for you."
    , rule = "**Unproved** means this attempt didn’t settle the claim. To show the claim is false, find a counterexample."
    , guide =
        question
            "What changed when we switched from `refl` to `compute 0`?"
            ( "How much work the checker could do.", "The two expressions inside `equal` did not change." )
            ( "What Undo must return.", "Find the last line of the proof." )
    , solo =
        question
            "You suspect a function always discards older drafts. The search stops. What would disprove your suspicion?"
            ( "A call that returns a nonempty older history.", "One surviving draft contradicts “always discards”." )
            ( "Another failed search.", "Think about an observable result." )
    , review =
        question
            "Does a timeout prove that a claim is false?"
            ( "No, the search ran out of time.", "A limit on search says nothing by itself about truth." )
            ( "Yes, a true claim would always finish.", "A limit on search says nothing by itself about truth." )
    , labs = [ 13, 4, 5 ]
    , challenge = Nothing
    , source = Just ( "src/Prover/Search.elm", "proveFormulaAuto" )
    }
