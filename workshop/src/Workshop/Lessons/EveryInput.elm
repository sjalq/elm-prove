module Workshop.Lessons.EveryInput exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill7, skill8, skill9, skill10, skill11, skill12 ]


skill7 : Lesson
skill7 =
    { number = 7
    , slug = "cover-every-choice"
    , group = "Get from one test to every input"
    , title = "Cover every input"
    , heading = "How to prove a switch works by checking every case"
    , needs = [ 3 ]
    , situation = "Your editor has a preview switch. You want two clicks to put it back where it started. Could two tests prove that?"
    , need = "You need to know that no input is missing. A `Bool` gives you just two possibilities."
    , walk = "Let’s start once with the preview visible and once with it hidden."
    , code = """flipTwice visible =
    visible |> not |> not"""
    , explanation = "Starting on gives you on, off, on. Starting off gives you off, on, off. There’s no third starting setting."
    , rule = "A **proof** explains why a claim must hold. Our proof has two parts. The calculations worked, and the type tells us we covered every input."
    , guide =
        question
            "You tested two clicks starting from `True` and again from `False`. Why does that cover every starting value?"
            ( "Every Boolean is one of the two we checked.", "The type tells us the list of inputs is complete." )
            ( "Two passes are enough for any function.", "Could an Elm `Bool` have a third value?" )
    , solo =
        question
            "You test an Elm type `Colour = Red | Green | Blue` with just Red and Blue. What is missing?"
            ( "The Green case.", "The function could still fail on Green." )
            ( "Another Red test.", "Look for a constructor you did not try." )
    , review =
        question
            "Do tests at stack heights zero and one cover every stack?"
            ( "No, a stack can hold two drafts.", "A nonempty stack can contain another nonempty stack." )
            ( "Yes, those are the two constructors.", "A nonempty stack can contain another nonempty stack." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill8 : Lesson
skill8 =
    { number = 8
    , slug = "read-for-every"
    , group = "Get from one test to every input"
    , title = "Read “for every”"
    , heading = "How to read a claim about every input using one name"
    , needs = [ 7 ]
    , situation = "You could list both starting settings for the preview. You couldn’t list every possible Undo history. How do you write one rule that covers them all?"
    , need = "Name the input once, then say what must happen for every choice."
    , walk = "Let’s practise with the switch. For every starting setting, flipping it twice gives the same setting back."
    , code = """[ flipTwice True == True
, flipTwice False == False
]"""
    , explanation = "Write the pattern as `flipTwice b = b`. Pick `True` for both copies of `b` and you get the first row. Pick `False` and you get the second."
    , rule = "Read `∀ b : Bool. flipTwice b = b` as “For every Boolean b, flipping b twice gives b back.”"
    , guide =
        question
            "In `flipTwice b = b`, choose `False` for `b`. What does the claim now say?"
            ( "`flipTwice False = False`", "You replace both occurrences with the same value." )
            ( "`flipTwice False = True`", "Which value was chosen for the right side?" )
    , solo =
        question
            "Read `∀ xs : List Int. List.reverse xs = xs`. How many lists must obey it for the claim to be true?"
            ( "Every list of integers.", "A list such as `[ 1, 2 ]` already breaks it." )
            ( "At least one list of integers.", "Read the first sign out loud." )
    , review =
        question
            "Which part of `∀ b : Bool. flipTwice b = b` tells you the allowed choices?"
            ( "`b : Bool`", "The type limits b to two values." )
            ( "The dot.", "The type limits b to two values." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill9 : Lesson
skill9 =
    { number = 9
    , slug = "arbitrary-stack"
    , group = "Get from one test to every input"
    , title = "Reason about any history"
    , heading = "How to cover every history by leaving its contents unknown"
    , needs = [ 8, 6 ]
    , situation = "You fixed Undo for two saved titles. You’d like to know it also works for a thousand. Trying another length always leaves a longer one."
    , need = "You need an argument that never depends on the contents or length of the history."
    , walk = "Let’s call the whole history `older`. Put Draft on top, then immediately take it off."
    , code = """restore older =
    older |> push "Draft" |> pop"""
    , explanation = "Saving Draft wraps `older` in a `Push`. Removing Draft unwraps it. The exact same `older` comes back, whether it holds zero titles or ten thousand."
    , rule = "We call `older` **arbitrary** because you could have chosen any stack. We still picked a particular title, Draft."
    , guide =
        question
            "For `older |> push \"Draft\" |> pop` to return Draft, did we assume `older` already contained a title?"
            ( "No. We remove the Draft we just saved.", "Adding Draft makes even an empty stack nonempty." )
            ( "Yes. Otherwise `pop` would fail.", "Which stack does pop receive?" )
    , solo =
        question
            "We used `\"Draft\"` in the proof. What must change to cover every possible title?"
            ( "Use a name like `draft` and make no assumption about its contents.", "The same steps work regardless of the text." )
            ( "Repeat the calculation with Final.", "Two chosen strings still leave other strings out." )
    , review =
        question
            "Does a proof that assumes a nonempty history cover `Empty`?"
            ( "No.", "The assumption excludes that starting state." )
            ( "Yes.", "The assumption excludes that starting state." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill10 : Lesson
skill10 =
    { number = 10
    , slug = "fill-the-argument"
    , group = "Get from one test to every input"
    , title = "Substitute an argument"
    , heading = "How to evaluate a call by substitution"
    , needs = [ 4 ]
    , situation = "You want to see exactly what `push` builds. You know the title is Draft, but you don’t know the earlier titles."
    , need = "**Substitution** means putting the arguments in place of the parameter names in a function’s body. An argument can itself be a name."
    , walk = "Let’s work out `push \"Draft\" saved` with the definition below."
    , code = """push draft older =
    Push draft older"""
    , explanation = "Where the function says `draft`, put `\"Draft\"`. Where it says `older`, put `saved`. We now know the outer shape of the stack."
    , rule = "That outer `Push` tells us which branch of `pop` will run. We can keep going without opening `saved`."
    , guide =
        question
            "The definition starts with `push draft older`. Which slot gets `x` in `push x s`?"
            ( "The draft slot.", "The first parameter is `draft`." )
            ( "The older history slot.", "Read the parameters in the definition." )
    , solo =
        question
            "For `pair a b = ( b, a, b )`, what does `pair 7 x` become?"
            ( "`( x, 7, x )`", "Both uses of `b` get `x`." )
            ( "`( 7, x, 7 )`", "Start by finding all the occurrences of `b`." )
    , review =
        question
            "What does `copy x = ( x, x )` give for `copy draft`?"
            ( "`( draft, draft )`", "Every occurrence receives the argument." )
            ( "`( draft, x )`", "Every occurrence receives the argument." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Elm.elm", "subst" )
    }


skill11 : Lesson
skill11 =
    { number = 11
    , slug = "open-pop"
    , group = "Get from one test to every input"
    , title = "Choose the matching branch"
    , heading = "How to predict which branch runs by opening a definition"
    , needs = [ 5, 10 ]
    , situation = "You want to work out what `pop` returns when both the saved title and the rest of the stack are unknown."
    , need = "The `case` only needs to see the outer constructor. In a proof, replacing a call with its definition is called **unfolding**."
    , walk = "Let’s unfold `pop` on a stack we just built with `Push draft older`."
    , code = """pop saved =
    case saved of
        Empty ->
            Nothing

        Push x rest ->
            Just ( x, rest )"""
    , explanation = "`Push` selects the second branch. The pattern binds `x` to `draft` and `rest` to `older`."
    , rule = "We’ve worked out the result, `Just ( draft, older )`, without needing a particular title or history."
    , guide =
        question
            "In `Push draft older |> pop`, do we need to know the length of `older` to choose a branch?"
            ( "No. The pattern stops at `rest`.", "The function returns the rest without looking inside it." )
            ( "Yes. We have to find the bottom.", "Is there a second `case`?" )
    , solo =
        question
            "What if the whole argument is an unknown stack `s` and all we see is `pop s`?"
            ( "Both branches are still possible.", "The input might be `Empty`." )
            ( "We know it must return `Just`.", "Which constructor can you see?" )
    , review =
        question
            "Can `pop (Push x Empty)` return `Nothing`?"
            ( "No.", "The outer constructor is Push." )
            ( "Yes.", "The outer constructor is Push." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/src/Stack.elm", "pop" )
    }


skill12 : Lesson
skill12 =
    { number = 12
    , slug = "check-the-steps"
    , group = "Get from one test to every input"
    , title = "Explain why Undo works"
    , heading = "How to prove Undo works by following two definitions"
    , needs = [ 9, 11 ]
    , situation = "You’re reviewing the fix. You want to explain why Undo keeps the older titles after any edit."
    , need = "You need steps another person can check against the definitions. Let `x` mean any title and `s` any history."
    , walk = "Let’s work out `s |> push x |> pop`."
    , code = """push x s =
    Push x s


pop saved =
    case saved of
        Empty ->
            Nothing

        Push x s ->
            Just ( x, s )"""
    , explanation = "Neither step inspected `x` or `s`. This is why the calculation covers every title and history."
    , rule = "A **formal proof** gives steps a computer can check. Its proven claim is a **theorem**. Using a proof to show code meets a precise requirement is **formal verification**."
    , guide =
        question
            "Trace `s |> push x |> pop`. Which result would change if `pop` dropped the history?"
            ( "The result after matching `Push`.", "Only the body of `pop` changed." )
            ( "The result of `push`.", "Find the first step that reads the edited function." )
    , solo =
        question
            "You proved that saving and removing a title restores the history. Does that prove the editor calls `push` on every keystroke?"
            ( "No, that needs a claim about the editor’s update code.", "We covered every input to these two functions. Their callers are a separate question." )
            ( "Yes, it covers all drafts.", "Did the calculation use the update function?" )
    , review =
        question
            "Which fact lets the same calculation cover arbitrary drafts?"
            ( "No step inspects the contents of the draft.", "The reasoning never depends on a particular string." )
            ( "We tried several strings.", "The reasoning never depends on a particular string." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/stack/proofs/StackProofs.elm", "roundTrip" )
    }
