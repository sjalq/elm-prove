module Workshop.Glossary exposing (Entry, all, forCode, forLesson)

{-| Look up whole tokens. A title like "Proof" in a string or a comment
mustn't send the reader to the proof library.
-}

import Course.Highlight as Highlight exposing (Kind(..))
import Course.Inline as Inline exposing (Inline(..))
import Dict exposing (Dict)
import Set
import Workshop.Content exposing (Lesson)


type alias Entry =
    { term : String, lesson : Int, meaning : String }


all : List Entry
all =
    [ Entry "claim" 1 "A statement we can check. For example, “Undo twice brings back Idea.”"
    , Entry "→" 1 "In an evaluation, read this as “gives us”. The expression on the left produces the value on the right."
    , Entry "proposition" 1 "Another word for a statement that can be true or false."
    , Entry "\"Idea\", \"Draft\", \"Final\"" 1 "Three successive titles of the same document. Each quoted title is a value of type `String`."
    , Entry "before" 1 "The document as it stands before we click Undo."
    , Entry "title" 1 "The text currently on screen."
    , Entry "history" 1 "The saved titles we can go back to, most recent first."
    , Entry "undo" 1 "Restore the first saved title and keep the rest for later clicks. The version we’re testing loses the rest."
    , Entry "after" 1 "The document the editor actually returned."
    , Entry "passes" 1 "The result of the test. `True` means the particular thing we checked matched."
    , Entry "|>" 1 "Pass the value on the left to the function on the right. Read a chain from left to right."
    , Entry "==" 2 "An Elm comparison. It returns `True` or `False` for the two values you give it."
    , Entry "equality" 2 "A claim that two expressions have the same value. On paper we write `=`. In Elm a single `=` introduces a definition."
    , Entry "witness" 3 "One input that makes a claim true. It shows the result is possible."
    , Entry "Stack" 4 "A history you can add to and remove from at one end. The last item saved is the first to come off."
    , Entry "Empty" 4 "A stack with no saved items."
    , Entry "Push" 4 "The constructor. `Push x s` is a stack with x on top of the earlier stack s."
    , Entry "push" 4 "The function that saves one item. Its definition builds a `Push` value."
    , Entry "peek" 4 "Read the top item without removing it. The result is `Nothing` if the stack is empty."
    , Entry "pop" 5 "Take off the top item. A nonempty stack gives `Just ( item, remainingStack )`."
    , Entry "older" 5 "The stack underneath the most recent title. We want to get this exact stack back."
    , Entry "badPop" 6 "The deliberately broken version. It returns the top title but throws away every earlier title."
    , Entry "counterexample" 6 "One input for which a claim fails. It disproves a promise about every input."
    , Entry "proof" 7 "A reason the claim holds for every input it covers. For Bool we can check both possible inputs."
    , Entry "flipTwice" 7 "Flip a Boolean twice. Starting with True gives False and then True again."
    , Entry "∀" 8 "Read “for every”. `∀ x : Int.` means “for every integer x”. What comes after the dot has to work for every choice."
    , Entry "arbitrary" 9 "Leave the choice up to the caller. The proof has to work whichever value they choose."
    , Entry "substitution" 10 "Put an argument in place of the name used for it in a definition."
    , Entry "unfolding" 11 "Open a function by replacing the call with its definition and filling in the arguments."
    , Entry "formal proof" 12 "A chain of justified steps written precisely enough for a checker to verify."
    , Entry "formal verification" 12 "Show that code meets a stated requirement by checking a proof of that requirement."
    , Entry "theorem" 12 "A statement you’ve proved. You can refer to it in another proof."
    , Entry "Prop" 13 "The proof library’s type for a proposition, a statement we still have to justify."
    , Entry "equal" 13 "`equal left right` makes a statement that the two expressions have the same value. The checker still needs a reason."
    , Entry "Steps" 14 "The proof method you want elm-prove to try."
    , Entry "elm-prove" 14 "The checker in this project. It reads your Elm proof declarations and checks the reasoning against the program."
    , Entry "Proof" 14 "The Elm type of a declaration elm-prove should check. The type alone says nothing about whether the proof succeeded."
    , Entry "goal" 14 "The precise statement the checker is asking you to establish."
    , Entry "todo" 14 "Leave this part of the proof open. The checker can show what still needs proving."
    , Entry "refl" 15 "Every value equals itself. That’s reflexivity, shortened to `refl`. The checker can calculate first, then see if both sides match."
    , Entry "reflexivity" 15 "A value equals itself. `refl` is the proof step that uses this fact."
    , Entry "roundTrip" 16 "The name of our proof that saving then removing an item gives back that item and all of the old history."
    , Entry "reduction" 16 "Calculate an expression one definition or branch at a time. For example, `push x s` becomes `Push x s`."
    , Entry "compute" 17 "Set a limit on the calculation steps to try on each side. `compute 0` leaves the calls unopened."
    , Entry "auto" 17 "Ask the prover to search for suitable steps. The checker still has to verify them."
    , Entry "tactics" 17 "Ways to try to prove a claim. Different tactics can succeed or fail on exactly the same claim."
    , Entry "Unproved" 17 "This attempt didn’t establish the goal. Another method might still work."
    , Entry "top" 18 "A proof that peeking after a save returns the newly saved item."
    , Entry "specialisation" 18 "Use a proof about every input for a particular one, such as choosing 7 for x."
    , Entry "lemma" 18 "A proved statement you use while proving another one."
    , Entry "use" 19 "Finish using an earlier proof whose whole conclusion matches the current goal."
    , Entry "rewrite" 21 "Replace one expression by an equal one inside the goal. The final argument says how to continue afterwards."
    , Entry "proof by cases" 22 "Split the input into all the possibilities its type allows. Prove the result separately for each."
    , Entry "toggle" 22 "Swap On and Off. This gives two cases we can check separately."
    , Entry "append" 23 "Join two stacks, keeping all the recent items above the older ones."
    , Entry "recursion" 23 "Solve a problem by calling the same function on another input, here a shorter history."
    , Entry "base case" 24 "The starting case you can settle directly. For a stack that’s `Empty`."
    , Entry "induction step" 25 "Show that if the claim holds for the smaller history, adding one title preserves it."
    , Entry "induction" 26 "Prove the starting case and show how to extend the result by one step. Together those cover every finite size."
    , Entry "structural induction" 26 "Follow the way the input was built. Cover Empty, then show how to handle one Push around a smaller stack."
    , Entry "induction hypothesis" 26 "The claim for the smaller part that you can use while proving the next case."
    , Entry "induct" 27 "Ask elm-prove to follow the cases of the named input and use the result for smaller pieces."
    , Entry "appendEmpty" 27 "The proof that appending an empty backup leaves every history unchanged."
    , Entry "implication" 29 "An if-then promise. If the condition is true, the promised result must hold."
    , Entry "implies" 29 "`implies condition result` says that whenever the condition holds, the result must follow."
    , Entry "Status" 30 "The upload’s current state. It can be Queued, Running, Finished or Cancelled."
    , Entry "OperationLedger" 30 "The example Elm module that defines upload statuses and how each message changes them."
    , Entry "Event" 30 "A message the upload handler receives, such as Start or Cancel."
    , Entry "applyEvent" 30 "Take one message and the current status, then return the next status."
    , Entry "terminal state" 30 "An ending. Here an upload is over when it’s either Finished or Cancelled."
    , Entry "isTerminal" 30 "True for both success and cancellation. This test alone cannot tell them apart."
    , Entry "when" 31 "Limit a proof to inputs meeting the condition. Inside that proof you can assume the condition holds."
    , Entry "local assumption" 31 "Something you can rely on under a specific condition. The proof must keep track of that condition."
    , Entry "isQueued" 32 "Ask whether this upload is still waiting to start."
    , Entry "isFinished" 32 "Ask whether this upload succeeded."
    , Entry "vacuous truth" 32 "An if-then rule holds automatically if no input meets its condition."
    , Entry "guard" 33 "An actual check in the running code that decides whether a call happens."
    , Entry "startOperation" 33 "Set the status to Running. A caller has to decide whether starting is allowed."
    , Entry "safeStart" 33 "The wrapper that checks an operation is queued before starting it."
    , Entry "requires" 34 "Ask the checker to verify that each checked caller can justify a condition before making this call."
    , Entry "precondition" 34 "What needs to hold before a call. For example, we require an upload to be queued before starting."
    , Entry "invariant" 35 "A fact that holds initially and survives each step. After success, each event leaves the status Finished."
    , Entry "run" 36 "Process a list of messages in order, using the result of each step as the next starting status."
    , Entry "safety" 37 "A promise that something bad never happens, such as restarting a completed upload."
    , Entry "liveness" 37 "A promise that something eventually happens, such as an upload receiving a reply."
    , Entry "termination" 40 "The call finishes after finitely many steps for each allowed input."
    , Entry "total function" 40 "A function that returns a defined result for every allowed input."
    , Entry "termination measure" 41 "A count that can’t decrease forever and gets smaller with every recursive call."
    , Entry "countDown" 41 "Move one unit at a time from n to acc until n is zero or negative."
    , Entry "acc" 41 "The running total, short for accumulator. It stores the answer built up so far."
    , Entry "weave" 42 "Take one item from the first list, then swap the lists and continue."
    , Entry "terminatesBy" 42 "Tell the checker which decreasing quantity explains why recursion will stop."
    , Entry "model" 43 "The rules we choose to represent the part of the program we’re studying, such as how integers behave."
    , Entry "omega" 44 "Ask the prover to settle integer arithmetic, such as cancelling the two fixed amounts in `n + 2 - 2`."
    , Entry "intermediate result" 45 "A value computed on the way to the final answer. Rounding at this point can change everything after it."
    , Entry "rounding" 45 "If a number can’t be stored exactly, the browser uses a nearby value that fits. That changes what the next calculation receives."
    , Entry "target" 46 "The arithmetic rules selected for the proof. The runtime has to follow those rules for the result to apply."
    , Entry "size" 47 "Count a stack. Empty has size zero and each Push adds one."
    , Entry "sizeAppend" 48 "The proof that the size of a joined stack equals the sum of the two original sizes."
    , Entry "proof rule" 49 "A precise way of drawing a conclusion from facts already established."
    , Entry "transitivity" 49 "Join two equalities at the shared value. If a equals b and b equals c, then a equals c."
    , Entry "premises" 50 "The facts a rule needs. In a diagram they go above the line."
    , Entry "conclusion" 50 "The fact a rule gives you once you’ve checked its premises."
    , Entry "Expr" 51 "An Elm value that represents an expression in the program under study."
    , Entry "EVar" 51 "An input referred to by name. `EVar \"x\"` keeps the name x."
    , Entry "EInt" 51 "A specific integer written into the code."
    , Entry "EGlobal" 52 "A reference to a definition by its full name, such as Stack.push."
    , Entry "EApp" 52 "The representation of one function applied to one argument."
    , Entry "lowering" 52 "Translate different ways of writing an Elm expression into a smaller common set of operations."
    , Entry "formula" 53 "The checker’s representation of a claim. It describes what has to hold about the expressions."
    , Entry "FEq" 53 "The checker’s way of recording an equality between two expressions."
    , Entry "binder" 54 "The part that introduces a name and says which inputs it covers, such as `∀ x : Int.`"
    , Entry "FForAll" 54 "The part of a formula that records “for every” with a name, its type and the statement about it."
    , Entry "call by value" 55 "Elm evaluates a function’s argument before the function body runs, even if the body ignores that argument."
    , Entry "stepTotal" 55 "Check a proposed calculation while accounting for the work Elm must evaluate."
    , Entry "certificate" 56 "A saved claim and the proposed instructions for proving it. A checker can examine the instructions again."
    , Entry "node" 56 "One numbered instruction in a saved proof. It can refer to earlier results."
    , Entry "NRefl" 56 "An instruction to prove an expression equals itself."
    , Entry "NForAllIntro" 56 "An instruction to show a result for every permitted choice of an input."
    , Entry "symmetry" 57 "Turn an equality around. If a equals b, then b equals a."
    , Entry "RSym" 57 "The rule that reverses an equality."
    , Entry "RTrans" 57 "The rule that joins two equalities whose middle expressions match."
    , Entry "NCompute" 58 "An instruction to calculate on both sides, up to the indicated step counts, and compare."
    , Entry "trace" 59 "The individual rule applications the checker expands the saved instructions into."
    , Entry "kernel" 60 "The small part of the prover that checks the rules and produces checked theorems."
    , Entry "Theorem" 60 "A checked result created by the kernel. It can still depend on assumptions."
    , Entry "Spec" 60 "The module that defines the proof rules and checks their use."
    , Entry "step" 60 "Spec.step checks one rule against its inputs and returns a theorem if the rule applies."
    , Entry "NAssume" 61 "Record a fact for temporary use. The checker keeps track of which later results depend on it."
    , Entry "⊢" 61 "Read “we can show”. Assumptions go to the left and the fact you can show goes to the right."
    , Entry "⇒" 62 "Read “if … then …”. When the left side holds, the right side must follow."
    , Entry "discharging an assumption" 63 "Move a temporary assumption into the result as an explicit condition."
    , Entry "NDischarge" 63 "The instruction that turns an assumption into the if-part of the conclusion."
    , Entry "closed proof" 64 "A proof with no outstanding assumptions or unbound inputs."
    , Entry "closed" 64 "Check that nothing is left open and the conclusion really is the requested goal."
    , Entry "replay" 65 "Run the checker on saved instructions again, against the goal you want now."
    , Entry "soundness" 66 "An assurance that every accepted result follows from the stated rules."
    , Entry "accept" 67 "Check whether the certificate establishes the requested goal."
    , Entry "expandToSpec" 67 "Turn saved instructions into individual rules the kernel can check."
    , Entry "prog" 67 "The checker’s description of the program the proof concerns."
    , Entry "cert" 67 "The certificate supplied to the checker. It includes a claim and instructions."
    , Entry "derives" 67 "Check that the rules end in a closed proof of the requested goal."
    , Entry "expandStep" 68 "Expand one instruction and update the table of earlier results."
    , Entry "foldl" 68 "Take one instruction at a time from the left. Pass the updated state to the next instruction."
    , Entry "expandedTrace" 69 "The proof that the loop and the fold produce the same expansion."
    , Entry "acceptFoldSound" 69 "The proof that acceptance using the fold establishes the goal under the rules."
    , Entry "acceptSound" 69 "If the checker accepts this certificate, the expanded rules justify the requested goal."
    ]


dictionary : Dict String Entry
dictionary =
    all |> List.map (\item -> ( item.term, item )) |> Dict.fromList


codeTerms : Int -> String -> List String
codeTerms n source =
    let
        term t =
            if List.member t.kind [ Comment, Space ] then
                Nothing

            else if t.kind == Literal then
                if n <= 6 && List.member t.text [ "\"Draft\"", "\"Idea\"", "\"Final\"" ] then
                    Just "\"Idea\", \"Draft\", \"Final\""

                else
                    Nothing

            else if n > 6 && List.member t.text [ "undo", "history", "after", "title", "before", "passes" ] then
                Nothing

            else if (t.text == "use" && t.kind == Member) || (t.text == "step" && t.kind /= Member) || (t.text == "run" && not (List.member n [ 36, 37 ])) then
                Nothing

            else
                Just t.text
    in
    Highlight.tokens source |> List.filterMap term


unique : List String -> List Entry
unique terms =
    let
        add key ( seen, entries ) =
            if Set.member key seen then
                ( seen, entries )

            else
                case Dict.get key dictionary of
                    Just entry ->
                        ( Set.insert key seen, entry :: entries )

                    Nothing ->
                        ( seen, entries )
    in
    List.foldl add ( Set.empty, [] ) terms |> Tuple.second |> List.reverse


forCode : Int -> String -> List Entry
forCode n source =
    codeTerms n source |> unique |> contextual n


contextual : Int -> List Entry -> List Entry
contextual n entries =
    let
        includes term =
            List.any (\entry -> entry.term == term) entries

        choose entry =
            if entry.term == "claim" && n >= 14 then
                Just { entry | lesson = 14, meaning = "`claim goal steps` pairs the statement you want proved with the steps you want the checker to try." }

            else if entry.term == "reflexivity" && includes "refl" then
                Nothing

            else if entry.term == "induction" && includes "structural induction" then
                Nothing

            else
                Just entry
    in
    List.filterMap choose entries


forLesson : Lesson -> String -> List Entry
forLesson lesson source =
    let
        inline part =
            case part of
                Strong term ->
                    [ term, String.toLower term ]

                Code code ->
                    codeTerms lesson.number code

                _ ->
                    []

        extra =
            case lesson.number of
                1 ->
                    [ "claim", "proposition", "\"Idea\", \"Draft\", \"Final\"" ]

                5 ->
                    [ "Stack" ]

                8 ->
                    [ "∀" ]

                15 ->
                    [ "refl" ]

                16 ->
                    [ "reduction", "refl" ]

                38 ->
                    [ "when", "isTerminal" ]

                45 ->
                    [ "rounding" ]

                51 ->
                    [ "Expr" ]

                52 ->
                    [ "Expr" ]

                54 ->
                    [ "∀", "binder" ]

                56 ->
                    [ "NRefl", "NForAllIntro" ]

                59 ->
                    [ "node", "trace", "NCompute" ]

                63 ->
                    [ "⊢", "⇒" ]

                65 ->
                    [ "replay", "certificate" ]

                66 ->
                    [ "certificate", "node" ]

                68 ->
                    [ "node", "expandStep" ]

                69 ->
                    [ "acceptSound", "accept", "derives" ]

                _ ->
                    []
    in
    [ lesson.need, lesson.walk, lesson.explanation, lesson.rule ]
        |> List.concatMap (Inline.parse >> List.concatMap inline)
        |> (++) (codeTerms lesson.number source)
        |> (++) extra
        |> unique
        |> contextual lesson.number
