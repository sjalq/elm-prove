module Course.Content.Bounding exposing (commandLine, contracts, finePrint, measure, structural, targets, termination)

{-| Branch three: the fine print. What has to be true before a proof means
anything, and what a PASS line does and does not cover.
-}

import Course.Content.Kit as Kit
import Course.Engine as Engine
import Course.Figures.Bounding as Figures
import Course.Skill exposing (Block(..), Check(..), Exhibit(..), Expectation(..), Extra(..), Lesson)
import Course.Sources as Sources


commandLine : Lesson
commandLine =
    { teaches = []
    , blocks =
        [ Para "Everything on these pages also runs in a terminal, and that is how you will use elm-prove on your own code. A project keeps its proofs in a folder next to its code. This is the stack example from the repo:"
        , Plain """
examples/stack/
    elm.json
    src/Stack.elm
    proofs/StackProofs.elm
"""
        , Para "`StackProofs.elm` is an ordinary Elm module that imports `Proof`, like the files you have been editing here. Point `check` at the folder. It reads every Elm file under it, except in folders named `tests`, `elm-stuff`, `node_modules`, `.git` and `dist`, and checks every function that returns a `Proof`:"
        , Transcript "elm-prove check examples/stack" """
elm-prove check: PASS (5/5 verified) [exact (mathematical Int)]
  [OK]   StackProofs.roundTrip [theorem] (3 nodes)
  [OK]   StackProofs.peekPush [theorem] (3 nodes)
  [OK]   StackProofs.appendEmpty [theorem] (12 nodes)
  [OK]   StackProofs.appendAssoc [theorem] (14 nodes)
  [OK]   StackProofs.sizeAppend [theorem] (95 nodes)
"""
        , Points
            [ "Each row is one proof. `[OK]` is the ✓ on these pages. After it come the module and the name of the proof."
            , "`[theorem]` says the row came from a `claim`. _Theorem_ is the mathematician's word for a claim that has a proof."
            , "`(3 nodes)` is the size of the proof the prover wrote down for itself. The Trust it branch opens that up."
            , "The first line adds the rows up. It says `PASS` only when no row is `[FAIL]`. Leave the square brackets at its end for _Which integers?_."
            ]
        , Picture Figures.checkPrintout
        , Para "A line that starts with `[ERROR]` is not a row: the prover could not read your files. It reads your own Elm and a fixed part of the core library, about a hundred functions from `List`, `Maybe`, `Dict` and the like. It reads no packages. One file that imports `Html`, or calls `List.sum`, stops the whole run. So on a real project, name what the proofs need in place of the whole folder: `elm-prove check proofs src/Stack.elm`."
        , Para "In this repo the command is spelled `node bin/elm-prove.js`, and it needs one `npm run build` first. The printouts in this course shorten that to `elm-prove`."
        ]
    , check =
        Answer
            [ { ask = "A teammate ran `check` on a small project of their own, and it printed this. How many of its claims are proved?"
              , shows = Printed failingRun
              , options =
                    [ { text = "None. One failure spoils the run."
                      , correct = False
                      , why = "Each row stands alone. Only the first line turns to `FAIL`."
                      }
                    , { text = "Two: every row but `sizeOfTwo`."
                      , correct = True
                      , why = "Every `[OK]` row is a proved claim, and the first line counts them: `2/3`. Under the `[FAIL]` row come its goal and the message you know from _Proof by running it_."
                      }
                    , { text = "Three. The first line says so."
                      , correct = False
                      , why = "It says `2/3`: two of the three."
                      }
                    ]
              }
            , { ask = "Another teammate points `check` at a whole app, and it prints this. What happened?"
              , shows = Printed errorRun
              , options =
                    [ { text = "Every claim in the app is false."
                      , correct = False
                      , why = "`0/0`: not one claim was looked at."
                      }
                    , { text = "The proofs passed, and only `Html` is left unproved."
                      , correct = False
                      , why = "Nothing passed. With an `[ERROR]` there are no rows at all."
                      }
                    , { text = "The prover could not read a file that imports `Html`, so it checked nothing."
                      , correct = True
                      , why = "It reads no packages. Naming the proofs folder and the modules the proofs need gets the run going."
                      }
                    ]
              }
            , { ask = "You add this function to `StackProofs.elm` and run `check` on the stack example again. How many rows does it print?"
              , shows = Source """
double : Int -> Int
double n =
    n + n
"""
              , options =
                    [ { text = "Five, as before."
                      , correct = True
                      , why = "Only a function that returns a `Proof` gets a row. `double` is ordinary code that happens to live in the proofs folder."
                      }
                    , { text = "Six. Everything in the proofs folder is checked."
                      , correct = False
                      , why = "Every file there is read. A row is printed only for a function whose result is a `Proof`."
                      }
                    , { text = "None. A proofs module may hold nothing but proofs."
                      , correct = False
                      , why = "It is an ordinary Elm module. Helpers are welcome in it."
                      }
                    ]
              }
            ]
    }


{-| What `elm-prove check` really printed for a three-claim project whose last
claim gives the wrong size.
-}
failingRun : String
failingRun =
    """
elm-prove check: FAIL (2/3 verified) [exact (mathematical Int)]
  [OK]   StackChecks.popOfEmpty [theorem] (1 nodes)
  [OK]   StackChecks.peekOfOne [theorem] (1 nodes)
  [FAIL] StackChecks.sizeOfTwo [theorem]
          goal: (Stack.size ((Stack.push 9) ((Stack.push 7) Stack.Empty))) == 3
          Linear normal forms differ: 2 /= 3
"""


{-| What `elm-prove check` really printed for a folder in which one module
imports `Html`.
-}
errorRun : String
errorRun =
    """
elm-prove check: FAIL (0/0 verified) [exact (mathematical Int)]
  [ERROR] Unresolved import Html
"""


termination : Lesson
termination =
    { teaches = [ "terminat", "kernel" ]
    , blocks =
        [ Para "Every proof so far treated a function call as a value. `Stack.size s` is some integer, so the laws of integers apply to it. That is only safe if the call actually returns. Here is a function that never does:"
        , Code """
bad : Int -> Int
bad n =
    1 + bad n
"""
        , Picture Figures.returnsOrLoops
        , Para "Suppose the prover took `bad n` for an integer anyway. By its own definition, `bad n == 1 + bad n`. Take `bad n` away from both sides and you are left with `0 == 1`. Add `1` to both sides and `1 == 2`, again and `2 == 3`, and soon every number equals every other. A prover that proves everything proves nothing."
        , Picture Figures.zeroIsOne
        , Para "A function that returns for every input is said to **terminate**. Before the prover reasons about a call as a value, it wants to know that the function terminates:"
        , Run
            (Kit.onStack "termination-first" [ "claim", "equal", "omega", "refl" ]
                |> Kit.with loop "import Loop" [ "claim", "equal", "omega", "refl" ]
                |> Kit.code """
unfolds : Int -> Proof
unfolds n =
    claim (equal (Loop.bad n) (1 + Loop.bad n)) refl


sizeMinusSize : Stack a -> Proof
sizeMinusSize s =
    claim (equal (Stack.size s - Stack.size s) 0) omega


badMinusBad : Int -> Proof
badMinusBad n =
    claim (equal (Loop.bad n - Loop.bad n) 0) omega
"""
                |> Kit.expecting
                    [ Verifies "unfolds"
                    , Verifies "sizeMinusSize"
                    , Fails "badMinusBad" "Kernel rejected node 2 (NIntAxiom)"
                    , Unterminated [ "Loop.bad" ]
                    ]
                |> Kit.extra ShowUnproven
            )
        , Points
            [ "`unfolds` is fine. It says only that the left side evaluates to the right side, and one step of running the code shows that. It does not say that either side is a number. The harm in the argument above came one step later, when `bad n` was taken away from both sides."
            , "`sizeMinusSize` is fine. `Stack.size` always returns, so `Stack.size s` is an integer and `omega` may use the integer laws on it."
            , "`badMinusBad` is that harmful step, and it is refused. The **kernel** is the part of elm-prove with the last say on every step of a proof; the Trust it branch opens it up. A _node_ is one step of the proof as the prover wrote it down. `NIntAxiom` names what step 2 tried to use: an integer law. It was not allowed, because nothing shows that `Loop.bad n` ever is an integer."
            ]
        , Para "The line under the results is this page's own. It names the functions the prover could not show to terminate."
        ]
    , check =
        Answer
            [ { ask = "`spin` never returns. Which of these does the prover still accept? Tick every one."
              , shows = Source """
spin : Int -> Int
spin n =
    spin (n + 1)
"""
              , options =
                    [ { text = "`equal (Spin.spin n) (Spin.spin (n + 1))` by `refl`"
                      , correct = True
                      , why = "One step of running the code turns the left side into the right side. Nothing here needs a number."
                      }
                    , { text = "`equal (Spin.spin n - Spin.spin n) 0` by `omega`"
                      , correct = False
                      , why = "That is an integer law, and nothing shows that `Spin.spin n` ever is an integer."
                      }
                    , { text = "`equal (Spin.spin n) (Spin.spin n)` by `refl`"
                      , correct = True
                      , why = "Anything equals itself. No integer law is needed for that."
                      }
                    ]
              }
            ]
    }


loop : Engine.File
loop =
    { path = "src/Loop.elm"
    , content = """module Loop exposing (bad)


bad : Int -> Int
bad n =
    1 + bad n
"""
    }


structural : Lesson
structural =
    { teaches = [ "structural" ]
    , blocks =
        [ Para "How does the prover know that `Stack.size` terminates and `Loop.bad` does not? It does not run them. It looks at the shape of the recursion:"
        , Code """
size : Stack a -> Int
size s =
    case s of
        Empty ->
            0

        Push _ rest ->
            1 + size rest
"""
        , Para "The recursive call is handed `rest`, a piece that the `case` took out of `s`. A piece is strictly smaller than the whole, and a stack is built from finitely many `Push`es, so the calls have to run out. It is the argument that made induction safe, applied to code. Recursion of this shape is called **structural**."
        , Picture Figures.oneBlockShorter
        , Para "elm-prove accepts a function on its own when it does not call itself at all, or when one of its parameters gets structurally smaller at every recursive call. Everything the function calls has to be accepted as well. Whatever is left ends up on the list:"
        , Run
            (Kit.onMerge "structural-first" [ "claim", "equal", "refl" ]
                |> Kit.code """
weaveEmptyLeft : List Int -> Proof
weaveEmptyLeft ys =
    claim (equal (Merge.weave [] ys) ys) refl
"""
                |> Kit.expecting
                    [ Verifies "weaveEmptyLeft"
                    , Unterminated [ "Merge.countDown", "Merge.weave" ]
                    ]
                |> Kit.extra ShowUnproven
            )
        , Para "Here is `weave`, from the `Merge.elm` tab. (The tab is the repo's file without its comments: they give away the next lesson.)"
        , Code """
weave : List Int -> List Int -> List Int
weave xs ys =
    case xs of
        [] ->
            ys

        x :: xt ->
            x :: weave ys xt
"""
        , Para "The recursive call swaps the two lists, so neither parameter keeps shrinking: `ys` lands where `xs` was. `countDown`, in the same tab, recurses on `n - 1`, and an `Int` has no pieces for a `case` to take out. Both terminate. The prover just cannot see it from the shape."
        , Picture Figures.weaveSwaps
        , Para "It will still evaluate them on inputs it can see, which is why `weaveEmptyLeft` went through."
        ]
    , check =
        Answer
            [ { ask = "Which of these four does elm-prove accept as terminating without any help? Tick every one."
              , shows = Source """
sum : Stack Int -> Int
sum s =
    case s of
        Empty ->
            0

        Push x rest ->
            x + sum rest


twice : Int -> Int
twice n =
    n + n


half : Int -> Int
half n =
    if n <= 1 then
        0

    else
        1 + half (n - 2)


interleave : Stack a -> Stack a -> Stack a
interleave a b =
    case a of
        Empty ->
            b

        Push x rest ->
            Push x (interleave b rest)
"""
              , options =
                    [ { text = "`sum`"
                      , correct = True
                      , why = "Structural: the recursive call gets `rest`, a piece of `s`."
                      }
                    , { text = "`twice`"
                      , correct = True
                      , why = "It never calls itself."
                      }
                    , { text = "`half`"
                      , correct = False
                      , why = "It terminates, but `n - 2` is not a piece of `n`. An `Int` has no pieces."
                      }
                    , { text = "`interleave`"
                      , correct = False
                      , why = "It terminates, but neither parameter shrinks in place: the call passes `b` where `a` was, and a piece of `a` where `b` was."
                      }
                    ]
              }
            ]
    }


measure : Lesson
measure =
    { teaches = [ "`terminatesBy`", "measure" ]
    , blocks =
        [ Para "`countDown` is on the list, so the prover will not reason about `Merge.countDown n acc` as a number, just as it would not for `Loop.bad n`. A pity, because you can say in one breath why it terminates: `n` goes down by one on every call, and the calls stop once it is zero or less."
        , Code """
countDown : Int -> Int -> Int
countDown n acc =
    if n <= 0 then
        acc

    else
        countDown (n - 1) (acc + 1)
"""
        , Para "That sentence is a proof. `terminatesBy` is how you write it down:"
        , Run
            (Kit.onMerge "measure-first" [ "claim", "equal", "omega", "terminatesBy" ]
                |> Kit.code """
countDownEnds : Int -> Int -> Proof
countDownEnds n acc =
    terminatesBy (Merge.countDown n acc) n


sameMinusSame : Int -> Int -> Proof
sameMinusSame n acc =
    claim (equal (Merge.countDown n acc - Merge.countDown n acc) 0) omega
"""
                |> Kit.expecting
                    [ Verifies "countDownEnds"
                    , GoalIs "countDownEnds" "(∀n : Int. (∀acc : Int. ((n <= 0) == False => ((0 <= n) == True /\\ ((n - 1) < n) == True))))"
                    , Verifies "sameMinusSame"
                    , Unterminated [ "Merge.weave" ]
                    , Without "countDownEnds" (Fails "sameMinusSame" "Kernel rejected node 2 (NIntAxiom)")
                    ]
                |> Kit.extra ShowUnproven
            )
        , Named "measure" "`terminatesBy call measure` names a **measure**: an integer that says how much work is left. The prover turns your one line into the goal above."
        , Points
            [ "`(n <= 0) == False =>` reads: whenever the function is about to call itself. The call sits in the `else` branch, and that is where `n <= 0` is `False`."
            , "`(0 <= n) == True` reads: the measure is not negative."
            , "`((n - 1) < n) == True` reads: and the call it makes has a smaller measure."
            ]
        , Para "An integer that cannot go below zero cannot keep getting smaller forever. So the calls stop."
        , Picture Figures.measureBars
        , Para "With the measure accepted, `countDown` is off the list, and `sameMinusSame` goes through. It is the very claim that was refused for `Loop.bad`. Delete `countDownEnds`, run again, and it is refused here too."
        ]
    , check =
        Solve
            (Kit.onMerge "measure-weave" [ "terminatesBy" ]
                |> Kit.task "`weave` (in the `Merge.elm` tab) swaps its two lists on every call, and the measure below is refused. Read the message like the goal above. _Obligation_ is the prover's word for a goal it opened by itself. `(case xs of ...) == False` and `xs == (x :: xt)` place you at the recursive call: not in the `[]` branch, with `xs` being `x :: xt`. Then come the two things to show. `Auto` is the prover searching for a proof by itself, and the one after _Auto could not prove_ is the one it failed on. Find a measure that does get smaller on every call."
                |> Kit.code """
weaveEnds : List Int -> List Int -> Proof
weaveEnds xs ys =
    terminatesBy (Merge.weave xs ys) (List.length xs)
"""
                |> Kit.solveBySwapping [ ( "(List.length xs)", "(List.length xs + List.length ys)" ) ]
                |> Kit.mustTerminate [ "Merge.weave" ]
                |> Kit.expecting [ Fails "weaveEnds" "Auto could not prove: ((List.length ys) < (List.length xs)) == True" ]
                |> Kit.extra ShowUnproven
                |> Kit.hints
                    [ "After the swap, the next call has `ys` in first place. Its measure would be `List.length ys`, and nothing makes that smaller than `List.length xs`."
                    , "Pick a number that both lists contribute to. Every call drops one element from one of them."
                    , "`List.length xs + List.length ys`."
                    ]
            )
    }


contracts : Lesson
contracts =
    { teaches = [ "`requires`", "precondition", "contract" ]
    , blocks =
        [ Para "In the ledger, `startOperation` flips an operation to `Running`. It is only meant for queued operations, and nothing in its type says so:"
        , Code """
startOperation : Operation -> Operation
startOperation op =
    { op | status = Running }
"""
        , Para "A proof file can say it. There is no reason to write this time: at every call, the prover searches for the proof by itself. Its messages call that search `Auto`."
        , Run
            (Kit.onLedger "contracts-first" [ "requires" ]
                |> Kit.code """
startNeedsQueued : Operation -> Proof
startNeedsQueued op =
    requires (op |> isQueued) (op |> startOperation)
"""
                |> Kit.expecting
                    [ Verifies "startNeedsQueued @ OperationLedger.safeStart#1"
                    , GoalIs "startNeedsQueued @ OperationLedger.safeStart#1" "(∀op : {id : String, retries : Int, status : OperationLedger.Status}. ((OperationLedger.isQueued op) == True => (OperationLedger.isQueued op) == True))"
                    ]
            )
        , Named "requires" "`requires condition call` puts a **precondition** on a function: the call is only allowed where the condition holds. That is a **contract**. The second argument is a sample call. It says which function is meant, and gives its argument a name for the condition to use. Nothing is proved about `startOperation` itself. Every caller is put on the hook. Handing the function on as a value, as in `List.map startOperation ops`, is refused outright: the prover cannot see where it will end up being called."
        , Para "Read the name of the row, `startNeedsQueued @ OperationLedger.safeStart#1`, as: the contract, then `@` and the function that makes the call, then `#` and the number of the call, counted across every caller. The prover went through every file it was given, found every place that calls `startOperation`, and opened one goal for each. `safeStart` makes its call inside `if isQueued op then`. At that spot `isQueued op == True` is a hypothesis, so the goal reads _if it is queued, it is queued_."
        , Para "The payoff comes later, when somebody adds a caller. Nobody has to remember the rule. The next run fails until the new call is guarded."
        , Picture Figures.contractFence
        ]
    , check =
        Solve
            (Kit.editing "contracts-guard"
                "src/Shortcuts.elm"
                "module Shortcuts exposing (quickStart)\n\nimport OperationLedger exposing (Operation, isQueued, startOperation)\n\n\n"
                [ contract, Sources.ledger ]
                |> Kit.task "Somebody added `quickStart`, a new caller of `startOperation`, and the contract in the `Contract.elm` tab now fails. The message names the caller. After _could not prove_ it gives the condition that nothing at that call guarantees. The proof is right and the code is wrong. Fix `quickStart`."
                |> Kit.code """
quickStart : Operation -> Operation
quickStart op =
    startOperation op
"""
                |> Kit.solution """
quickStart : Operation -> Operation
quickStart op =
    if isQueued op then
        startOperation op

    else
        op
"""
                |> Kit.mustHold [ "startNeedsQueued" ]
                |> Kit.expecting
                    [ Verifies "startNeedsQueued @ OperationLedger.safeStart#1"
                    , Fails "startNeedsQueued @ Shortcuts.quickStart#2" "Caller Shortcuts.quickStart may violate requires precondition of OperationLedger.startOperation"
                    ]
                |> Kit.hints
                    [ "The failing goal says: show `isQueued op == True` at the call. Right now nothing at that spot knows it."
                    , "Guard the call: `if isQueued op then startOperation op else op`."
                    ]
            )
    }


contract : Engine.File
contract =
    { path = "proofs/Contract.elm"
    , content = """module Contract exposing (..)

import OperationLedger exposing (Operation, isQueued, startOperation)
import Proof exposing (Proof, requires)


startNeedsQueued : Operation -> Proof
startNeedsQueued op =
    requires (op |> isQueued) (op |> startOperation)
"""
    }


targets : Lesson
targets =
    { teaches = [ "overflow", "target" ]
    , blocks =
        [ Para "What is an `Int`? In mathematics the integers go on forever. In a running program they do not. Compiled to JavaScript, an Elm `Int` is exact only up to 9007199254740991, and one step past that, adding `1` can change nothing. So is `x < x + 1` true for every `Int`? That depends on which `Int` you mean."
        , Run
            (Kit.onlyProofs "targets-first" [ "claim", "equal", "omega", "refl" ]
                |> Kit.code """
successorIsBigger : Int -> Proof
successorIsBigger x =
    claim (equal (x < x + 1) True) omega


addThenSubtract : Int -> Proof
addThenSubtract x =
    claim (equal ((x + 2) - 2) x) omega


smallNumbers : Proof
smallNumbers =
    claim (equal ((20 + 2) - 2) 20) refl
"""
                |> Kit.expecting
                    [ Verifies "successorIsBigger"
                    , Verifies "addThenSubtract"
                    , Verifies "smallNumbers"
                    , FailsOn Engine.JavaScript "successorIsBigger" "Unsafe arithmetic in js"
                    , FailsOn Engine.JavaScript "addThenSubtract" "Unsafe arithmetic in js"
                    , VerifiesOn Engine.JavaScript "smallNumbers"
                    , FailsOn Engine.EcoNative "successorIsBigger" "An intermediate sum may overflow"
                    , VerifiesOn Engine.EcoNative "addThenSubtract"
                    , VerifiesOn Engine.EcoNative "smallNumbers"
                    ]
                |> Kit.extra PickTarget
            )
        , Para "All three pass: by default elm-prove reads `Int` as the integers of mathematics. A **target** is where the compiled code is going to run, and each one has its own `Int`. `exact` is no machine. `js` is a browser. `eco-native` is machine code, from an Elm compiler called Eco. Pick another target above and watch:"
        , Compare [ "Target", "What `Int` means", "What changes" ]
            [ [ "`exact`", "The integers of mathematics. No largest number.", "Nothing. This is the default." ]
            , [ "`js`", "Elm compiled to JavaScript: exact only inside a safe range.", "Both claims about an unknown `x` are refused: nothing shows that every intermediate value stays in range." ]
            , [ "`eco-native`", "Signed 64-bit integers that wrap around.", "`x < x + 1` falls: one past the largest `Int` is the smallest. `(x + 2) - 2 == x` survives: round and back lands where it started." ]
            ]
        , Picture Figures.threeInts
        , Para "Both `js` refusals are right. At the edge of that range `x + 1` can come out as `x`, and `(x + 2) - 2` as one less than `x`."
        , Para "Running past the largest number a machine integer can hold is called **overflow**. Small known numbers never get near it, so `smallNumbers` passes everywhere."
        , Para "One trap: the prover itself runs on JavaScript, so on every target it refuses a written-out number past 9007199254740991. The endless integers of `exact` are for unknowns like `x`."
        , Para "In a terminal this is the `--target` flag, and the square brackets on the first line name the one used."
        ]
    , check =
        Answer
            [ { ask = "A claim verifies with `--target=exact` and is refused with `--target=js`. What do you know?"
              , shows = Bare
              , options =
                    [ { text = "It holds for the integers of mathematics. Nothing has been shown about large numbers in JavaScript."
                      , correct = True
                      , why = "That is exactly what the two runs say, and no more."
                      }
                    , { text = "The claim is false in JavaScript."
                      , correct = False
                      , why = "Refused means no proof was found. It might still hold there."
                      }
                    , { text = "It holds for every number a browser can represent."
                      , correct = False
                      , why = "That would be the `js` run passing, and it did not."
                      }
                    , { text = "The prover has a bug."
                      , correct = False
                      , why = "The two targets are two different questions. Different answers are no surprise."
                      }
                    ]
              }
            ]
    }


finePrint : Lesson
finePrint =
    { teaches = []
    , blocks =
        [ Para "This is what a run of elm-prove prints for the stack example in this repo:"
        , Transcript "elm-prove check examples/stack" """
elm-prove check: PASS (5/5 verified) [exact (mathematical Int)]
  [OK]   StackProofs.roundTrip [theorem] (3 nodes)
  [OK]   StackProofs.peekPush [theorem] (3 nodes)
  [OK]   StackProofs.appendEmpty [theorem] (12 nodes)
  [OK]   StackProofs.appendAssoc [theorem] (14 nodes)
  [OK]   StackProofs.sizeAppend [theorem] (95 nodes)
"""
        , Para "You can read every part of that now. The tag on a row says what kind of claim it is: `[theorem]` for a `claim`, `[measure]` for a `terminatesBy`, `[requires]` for one call of a contract."
        , Picture Figures.passCovers
        , Label "What PASS promises"
        , Points
            [ "Every listed claim holds for every input, exactly as its goal states it."
            , "It holds for the integers named in the brackets, and for no others."
            , "Every function that a proof treated as a value was first shown to terminate, by its shape or by a measure. A terminal does not list the others. `elm-prove check --json` does, under `nonTotalFunctions`."
            , "Every contract holds at every call of its function, in the files this run read."
            , "All of it is about the code as it is now. The next run checks again."
            ]
        , Label "What it does not promise"
        , Points
            [ "That the goal says what you meant. The prover proves the sentence you wrote."
            , "Anything about a function that no claim mentions. Not even that it returns: only the functions a proof leaned on were checked for that."
            , "A contract whose function is called nowhere in the files this run read. Its row says `[REGISTERED]`: nothing was checked, and the first line can still say `PASS`."
            , "Speed, memory, or what happens outside Elm: ports, HTTP, the DOM."
            , "Anything about other integers. Ask for JavaScript's, and one of the five is refused:"
            ]
        , Transcript "elm-prove check examples/stack --target=js" """
elm-prove check: UNPROVED (4/5 verified) [js (Elm JavaScript Int)]
  ...
  [FAIL] StackProofs.sizeAppend [theorem]
          Unsafe arithmetic in js. Could not establish safe integer bounds for every intermediate within the reduction budget.
"""
        , Para "`sizeAppend` is the only one of the five that adds numbers, so it is the only one a target can touch. `[FAIL]` on a row means _not proved_. It does not mean false, and on this target the first line says so itself: `UNPROVED`. On `exact` it says `FAIL` for the same thing."
        ]
    , check =
        Answer
            [ { ask = "Your module reports `PASS (5/5 verified) [exact (mathematical Int)]`. Which of these may you say? Tick every one."
              , shows = Bare
              , options =
                    [ { text = "The module has no bugs."
                      , correct = False
                      , why = "You know five facts about it. Everything no claim mentions is untouched."
                      }
                    , { text = "The five goals hold for every input."
                      , correct = True
                      , why = "That is the promise, word for word."
                      }
                    , { text = "The five goals also hold for very large numbers in the browser."
                      , correct = False
                      , why = "The brackets say `exact`. That is a `--target=js` question."
                      }
                    , { text = "The claims say what the team meant them to say."
                      , correct = False
                      , why = "Only a person reading the goals can check that."
                      }
                    , { text = "If a teammate changes the code and breaks one of the five, the next run will say so."
                      , correct = True
                      , why = "Proofs are checked against the code on every run."
                      }
                    ]
              }
            ]
    }
