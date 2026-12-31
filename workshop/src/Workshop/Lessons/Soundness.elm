module Workshop.Lessons.Soundness exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill66, skill67, skill68, skill69 ]


skill66 : Lesson
skill66 =
    { number = 66
    , slug = "check-the-checker"
    , group = "Check the checker"
    , title = "Understand a passing check"
    , heading = "How to assess a checker using soundness"
    , needs = [ 65 ]
    , situation = "You’re deciding whether to trust a passing build. What if a damaged certificate refers to a proof line that doesn’t exist?"
    , need = "You want every accepted certificate to establish the requested claim under the kernel’s rules. This direction of the guarantee is called **soundness**."
    , walk = "Let’s try a certificate with just one earlier line. Can the second instruction use line 99?"
    , code = ""
    , explanation = "A reference to line 99 supplies no proof at all. The checker must reject it. The function `Check.accept` reports its decision as a Boolean."
    , rule = "The theorem `acceptSound` connects a `True` result to the rules in `Spec`. Whether the search can find a proof for every true claim is a separate question."
    , guide =
        question
            "Which outcome would show that the checker is unsound?"
            ( "Acceptance with no valid supporting steps under the rules.", "Soundness constrains every yes." )
            ( "Search missing a true claim.", "Look for a wrong positive verdict." )
    , solo =
        question
            "Your true claim about an edit history times out. Did you just demonstrate a soundness bug?"
            ( "No.", "Nothing was incorrectly accepted." )
            ( "Yes.", "What answer did the checker give?" )
    , review =
        question
            "Does the soundness theorem guarantee that your claim captures what the user wanted?"
            ( "No.", "Even a valid statement can ask for too little." )
            ( "Yes.", "Even a valid statement can ask for too little." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "proofs/CheckProof.elm", "acceptSound" )
    }


skill67 : Lesson
skill67 =
    { number = 67
    , slug = "read-the-verdict"
    , group = "Check the checker"
    , title = "Trace a rejected proof"
    , heading = "How to explain a rejection by following a bad line reference"
    , needs = [ 66 ]
    , situation = "You want to find the exact point where a reference to line 99 makes the checker say no. Suppose the stored goal matches the one you asked for."
    , need = "The checker first expands saved instructions into individual rules. `Check.expandToSpec` returns `Nothing` if an instruction refers to a missing line."
    , walk = "Let’s follow the code in `Check.accept`. Here `cert` is the saved certificate, `prog` describes the program and `goal` is the claim."
    , code = """Check.expandToSpec prog cert
    |> Maybe.withDefault []
    |> Spec.derives prog goal"""
    , explanation = "`Maybe.withDefault []` turns the failed expansion into an empty list. `Spec.derives` checks whether those rules establish the goal. With no rules, there’s no final theorem."
    , rule = "That’s why the empty fallback rejects the proof. The pipe above shows the same calculation as the project’s `Check.accept` after it compares the goals."
    , guide =
        question
            "Where does the missing reference cause trouble?"
            ( "While expanding the saved instructions.", "The expander cannot find its required earlier line." )
            ( "Only when drawing a tick in the editor.", "What has to happen before a rule can be used?" )
    , solo =
        question
            "Expansion succeeds but the last theorem doesn’t match the goal. Will it pass?"
            ( "No, the final check fails.", "The kernel has to establish that particular goal." )
            ( "Yes, expansion was enough.", "Remember the closed-proof check." )
    , review =
        question
            "What if the certificate already names the wrong goal?"
            ( "Reject it before expansion.", "The source sets the question." )
            ( "Use the saved goal instead.", "The source sets the question." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Check.elm", "accept" )
    }


skill68 : Lesson
skill68 =
    { number = 68
    , slug = "fold-the-nodes"
    , group = "Check the checker"
    , title = "Remember earlier proof lines"
    , heading = "How to verify a loop by strengthening the claim"
    , needs = [ 67, 27 ]
    , situation = "You’re proving that the checker’s recursive loop gives the same result as `List.foldl`. At line 1, the next instruction needs the result from line 0."
    , need = "A proof that only works when the table is empty won’t help once line 0 is in it. You need to cover any starting table."
    , walk = "Let’s follow two instructions. The state passed to `Check.expandStep` records where earlier results can be found."
    , code = "List.foldl (Check.expandStep prog) startingState nodes"
    , explanation = "After the first instruction the table changes. Now the proof for the remaining list must work from that updated state. If the previous instruction failed, it must also work from `Nothing`."
    , rule = "This is a stronger induction claim. Proving the loop and fold agree for every starting state lets you reuse the smaller proof with exactly the state the first step produced."
    , guide =
        question
            "Why can’t we reset the table between instructions?"
            ( "A later line can depend on an earlier one.", "The second instruction needs the first result." )
            ( "It would make the list longer.", "What did line 0 add?" )
    , solo =
        question
            "The first instruction fails. Which starting state must a proof about the remaining instructions handle?"
            ( "The failure state too.", "The updated state can represent failure." )
            ( "A fresh successful state.", "Does an empty successful table record that failure?" )
    , review =
        question
            "What does the fold pass from one instruction to the next?"
            ( "The current expansion state.", "The result of each step becomes the next step’s input." )
            ( "Only the original certificate.", "The result of each step becomes the next step’s input." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "proofs/CheckProof.elm", "foldAt" )
    }


skill69 : Lesson
skill69 =
    { number = 69
    , slug = "follow-accept-sound"
    , group = "Check the checker"
    , title = "Read the checker’s own proof"
    , heading = "How to read a passing result using the checker’s proof"
    , needs = [ 68, 28 ]
    , situation = "Your build passed. A teammate asks what you can conclude from that. How do you answer from the project’s own proof?"
    , need = "One proof checks the fold. Another shows the real loop produces the same steps. We need both."
    , walk = "Let’s read the last two moves of `acceptSound` in `proofs/CheckProof.elm`, written as a pipe."
    , code = """acceptFoldSound prog goal cert
    |> use
    |> rewrite (expandedTrace prog cert)"""
    , explanation = "`rewrite` uses `expandedTrace` to replace the loop with the equivalent fold. The remaining goal matches `acceptFoldSound`, so `use` finishes."
    , rule = "If `Check.accept` returns `True`, the expanded steps satisfy `Spec.derives` for that goal. We still rely on the rules and the translation from Elm. And, as with Undo, we need to know we asked the right question."
    , guide =
        question
            "Why does the proof of `acceptSound` use `rewrite (expandedTrace prog cert)` before it can use `acceptFoldSound`?"
            ( "The earlier theorem and the goal describe expansion in different ways.", "The replacement makes the fold theorem fit." )
            ( "The goal has no inputs.", "Compare the loop with the fold." )
    , solo =
        question
            "Someone says this proves the editor never loses a draft. What else would you need?"
            ( "A claim about the editor’s behaviour and a checked proof of it.", "The theorem explains a checker verdict. You still have to ask about the actual program." )
            ( "Nothing else.", "Which function is named in acceptSound?" )
    , review =
        question
            "Does this theorem establish that the translation from Elm is flawless?"
            ( "No.", "It begins with an environment, goal and certificate already supplied." )
            ( "Yes.", "It begins with an environment, goal and certificate already supplied." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "proofs/CheckProof.elm", "acceptSound" )
    }
