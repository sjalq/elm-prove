module Workshop.Lessons.Reading exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill49, skill50, skill51, skill52, skill53, skill54, skill55 ]


skill49 : Lesson
skill49 =
    { number = 49
    , slug = "join-equalities"
    , group = "Read what the checker sees"
    , title = "Join two equalities"
    , heading = "How to compare two counts by joining equalities"
    , needs = [ 7 ]
    , situation = "You’re checking that a backup contains as many drafts as your editor. You already counted each history separately. How do those two results settle the comparison?"
    , need = "Find the value they have in common. If the local count equals 2 and 2 equals the backup count, then the counts agree."
    , walk = "Let’s use histories with different titles so we can see exactly what the comparison tells us."
    , code = """localCount =
    List.length [ "Draft", "Idea" ]


backupCount =
    List.length [ "Notes", "Outline" ]"""
    , explanation = "Both counts meet at 2. The histories differ, but the statement about their lengths is true."
    , rule = "A **proof rule** tells you what you can conclude from facts you’ve established. This rule is called **transitivity**. If `a = b` and `b = c`, you can conclude `a = c`."
    , guide =
        question
            "You have `localCount = 2` and `2 = backupCount`. Which value connects the two equalities?"
            ( "The number 2.", "The right side of the first equality matches the left side of the next." )
            ( "The title Draft.", "Find the value shared by both equalities." )
    , solo =
        question
            "You know `left = 3` and `4 = right`. Can you join those two equalities?"
            ( "No, the middle values differ.", "The rule requires matching values in the middle." )
            ( "Yes, both are counts.", "Could three equal four?" )
    , review =
        question
            "If two lists have the same length, do they have to contain the same items?"
            ( "No.", "The joined facts concern lengths only." )
            ( "Yes.", "The joined facts concern lengths only." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill50 : Lesson
skill50 =
    { number = 50
    , slug = "read-a-rule"
    , group = "Read what the checker sees"
    , title = "Read a rule on paper"
    , heading = "How to check a proof step by reading a rule on paper"
    , needs = [ 49 ]
    , situation = "You’re reading an explanation of the checker. It uses a short diagram to show why the local and backup counts agree. You want to tell which facts the writer had to establish first."
    , need = "The horizontal line means “the facts above justify the result below”."
    , walk = "Let’s call the local count `left` and the backup count `right`. Read the top two facts before looking at the bottom one."
    , code = ""
    , explanation = "Start with `left = 2`. The second fact lets you replace `2` with `right`. That gives you `left = right`."
    , rule = "The facts above the line are the **premises**. The result below is the **conclusion**. When the checker applies a rule it checks those premises before producing the conclusion."
    , guide =
        question
            "You use `left = 2` and `2 = right` to conclude `left = right`. Which of these is a premise?"
            ( "`left = 2`", "We use this fact to show that the two counts agree." )
            ( "`left = right`", "That’s the conclusion. Which fact helped us reach it?" )
    , solo =
        question
            "You have `a = b`. Which missing premise lets you conclude `a = c` in one move?"
            ( "`b = c`", "The middle b must meet another b." )
            ( "`a = a`", "You want the right-hand end to be c." )
    , review =
        question
            "Can a later step use an earlier conclusion as a premise?"
            ( "Yes.", "That is how a chain of reasoning grows." )
            ( "No.", "That is how a chain of reasoning grows." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill51 : Lesson
skill51 =
    { number = 51
    , slug = "keep-the-name"
    , group = "Read what the checker sees"
    , title = "Keep names and values distinct"
    , heading = "How to spot a hardcoded answer by reading the code as data"
    , needs = [ 14, 10 ]
    , situation = "Both previews show revision 7. One reads the current revision and the other always shows 7. You want to tell which one will still work after the next edit."
    , need = "The checker needs the expression that produced the answer. In `Elm.elm`, the type `Expr` represents code as Elm data. `EVar` records a name and `EInt` records an integer."
    , walk = "Let’s compare two functions when `revision` happens to be 7."
    , code = """fromModel revision =
    revision


fixed revision =
    7"""
    , explanation = "Pass 8 to both functions. Looking up `revision` now gives 8. The literal 7 stays 7."
    , rule = "Keeping the name lets the checker reason about the same program for other inputs. Saving only the answer from this run would lose that information."
    , guide =
        question
            "Which description still mentions a local parameter named `x`?"
            ( "`EVar \"x\"`", "`EVar` keeps the name so we can look up its value." )
            ( "`EInt 7`", "Would the representation change if the parameter were renamed?" )
    , solo =
        question
            "An editor displays a constant 42. Which representation records what the author actually wrote?"
            ( "`EInt 42`", "A number literal contains a number rather than a name." )
            ( "`EVar \"42\"`", "Was there a variable to look up?" )
    , review =
        question
            "Why keep an expression instead of just its current result?"
            ( "Other inputs may make it behave differently.", "A single run loses the distinction between a name and its current value." )
            ( "The current result is always wrong.", "A single run loses the distinction between a name and its current value." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Elm.elm", "Expr" )
    }


skill52 : Lesson
skill52 =
    { number = 52
    , slug = "record-a-call"
    , group = "Read what the checker sees"
    , title = "Read a piped call"
    , heading = "How to check argument order by reading a pipe as function calls"
    , needs = [ 51, 4 ]
    , situation = "Your proof depends on saving a title above a particular history. You need to check that the prover read the arguments to `push` in the order you intended."
    , need = "In `Expr`, `EGlobal` names a module function. `EApp` records giving one argument to a function. A two-argument call uses it twice."
    , walk = "Let’s follow the pipe. Call the function `fn` and the result of supplying the title `firstCall`."
    , code = """save draft older =
    older |> push draft"""
    , explanation = "The first argument to `push` is `draft`. The pipe supplies `older` last. The checker keeps that order by recording one application inside another."
    , rule = "Translating Elm syntax into this smaller set of expressions is called **lowering**. Both `push draft older` and `older |> push draft` produce the same two applications."
    , guide =
        question
            "For `older |> push draft`, what does `push draft` give you before the pipe supplies `older`?"
            ( "A function that still needs the stack.", "The history is the second argument." )
            ( "The final stack.", "What is the type of `push draft`?" )
    , solo =
        question
            "How many applications describe `saved |> peek`?"
            ( "One.", "The one argument is the stack." )
            ( "Two.", "Count arguments, not words." )
    , review =
        question
            "In `xs |> List.map f`, which argument reaches List.map first?"
            ( "`f`", "The pipe passes xs last." )
            ( "`xs`", "The pipe passes xs last." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Elm.elm", "Expr" )
    }


skill53 : Lesson
skill53 =
    { number = 53
    , slug = "read-the-request"
    , group = "Read what the checker sees"
    , title = "Extract the goal"
    , heading = "How to recover the exact goal from `claim`"
    , needs = [ 52, 15 ]
    , situation = "A proof search could find a correct argument for the wrong equality. You want the checker to remember your original question independently of the proposed answer."
    , need = "The project represents a claim as a piece of Elm data called a **formula**. Its constructor `FEq left right` says the two expressions must be equal."
    , walk = "Let’s trace the equality in `claim (equal x x) refl`. Which part would change if we chose another proof step?"
    , code = """same : Int -> Proof
same x =
    claim (equal x x) refl"""
    , explanation = "The checker takes the first argument of `claim` and records both uses of `x`. The step `refl` belongs to the proposed proof. Choosing another step would leave the equality unchanged."
    , rule = "An expression describes a piece of code. A formula describes what you claim about it. Now the checker can compare the conclusion it gets with the formula it expected."
    , guide =
        question
            "If you change `equal x x` to `equal x 7`, which part of the goal changes?"
            ( "The right side of the formula.", "The right expression would become `EInt 7`." )
            ( "The name of the proof method.", "Find 7 in the new question." )
    , solo =
        question
            "You replace `refl` with `auto` but keep the first argument of `claim`. Did the goal change?"
            ( "No.", "You changed the suggested method." )
            ( "Yes.", "Read the first argument again." )
    , review =
        question
            "Does `EInt 7` state an equality?"
            ( "No, it represents one expression.", "Two sides are needed for FEq." )
            ( "Yes, it says seven equals itself.", "Two sides are needed for FEq." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Spec.elm", "Formula" )
    }


skill54 : Lesson
skill54 =
    { number = 54
    , slug = "bind-the-input"
    , group = "Read what the checker sees"
    , title = "Read the scope of an input"
    , heading = "How to tell what a proof covers from its arguments"
    , needs = [ 53, 8 ]
    , situation = "You found an equality that says `x = x`. You need to know whether it was checked for one revision or for every integer."
    , need = "Look at where the name `x` comes from. A function argument introduces a name and its type. The two uses of `x` in the body refer to the same input."
    , walk = "Let’s read the type, the argument and the equality together. Here `∀` means “for every”."
    , code = """same : Int -> Proof
same x =
    claim (equal x x) refl"""
    , explanation = "The name `x` is available inside the function body. Connecting a name to the places it can be used is called **binding**."
    , rule = "The checker stores this “for every” statement using `FForAll`. It keeps a **binder**, the input name and type, together with the formula that must hold for that input."
    , guide =
        question
            "For `∀ x : Int. x = x`, who gets to choose `x`?"
            ( "Anyone can choose any allowed integer.", "A proof for every x has to survive any such choice." )
            ( "The proof can choose just 7.", "Read ∀ as “for every”." )
    , solo =
        question
            "Would a proof of `7 = 7` establish the claim for every integer?"
            ( "No, it is just one choice.", "The outer “for every” is missing." )
            ( "Yes, both sides match.", "What about choosing 8?" )
    , review =
        question
            "Which part specifies the allowed inputs?"
            ( "The binder.", "The binder records the input type." )
            ( "The name of the tactic.", "The binder records the input type." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Goal.elm", "extractProofFormula" )
    }


skill55 : Lesson
skill55 =
    { number = 55
    , slug = "before-the-call"
    , group = "Read what the checker sees"
    , title = "Respect evaluation order"
    , heading = "How to check an optimisation by following Elm’s evaluation order"
    , needs = [ 54, 40, 43 ]
    , situation = "A teammate wants to replace every call to `keep` with 7. The function ignores its argument. Could the edit change what happens when the program runs?"
    , need = "Elm evaluates the argument before entering the function. That order is called **call by value**."
    , walk = "Let’s compare an argument that finishes with a recursive call that never returns."
    , code = """keep _ =
    7


loop n =
    loop n"""
    , explanation = "Elm can calculate `1 + 2` and then return 7. With `loop 0`, it never reaches the body of `keep`. Replacing that whole call with 7 would change whether the program finishes."
    , rule = "The checker’s `Elm.stepTotal` has to account for the work the program must do, even when a function discards its argument."
    , guide =
        question
            "What runs first in `keep (loop 0)`?"
            ( "The calculation of `loop 0`.", "The function needs its argument evaluated first." )
            ( "The body of `keep`.", "Can the argument deliver a value?" )
    , solo =
        question
            "What must you establish before erasing a call just because its result goes unused?"
            ( "Evaluating it finishes safely under the chosen rules.", "Ignoring the result alone tells you nothing about evaluating the call." )
            ( "Its result is unused.", "A loop can be unused and still run." )
    , review =
        question
            "Could dropping an ignored calculation change whether a program finishes?"
            ( "Yes.", "Evaluating that calculation may be the source of the loop." )
            ( "No.", "Evaluating that calculation may be the source of the loop." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "src/Prover/Elm.elm", "stepTotal" )
    }
