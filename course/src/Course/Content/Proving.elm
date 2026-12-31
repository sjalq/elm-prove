module Course.Content.Proving exposing
    ( arithmetic
    , auto
    , bothHalves
    , cases
    , evaluation
    , hypotheses
    , impossible
    , induction
    , notFalse
    , proveIt
    , refl
    , rewrite
    , stuck
    , unknowns
    )

{-| Branch two: give a reason the prover accepts.
-}

import Course.Content.Kit as Kit
import Course.Engine as Engine
import Course.Figures.Proving as Figures
import Course.Figures.ProvingMore as More
import Course.Skill exposing (Block(..), Check(..), Exhibit(..), Expectation(..), Lesson)


evaluation : Lesson
evaluation =
    { teaches = [ "evaluat" ]
    , blocks =
        [ Para "A proof about code starts with knowing exactly what the code does. So here is how Elm runs an expression, slowed down until you can do it on paper. The code is a small stack:"
        , Code """
type Stack a
    = Empty
    | Push a (Stack a)


push : a -> Stack a -> Stack a
push x s =
    Push x s


pop : Stack a -> Maybe ( a, Stack a )
pop s =
    case s of
        Empty ->
            Nothing

        Push x rest ->
            Just ( x, rest )
"""
        , Para "And the expression is `Empty |> Stack.push 7 |> Stack.pop`:"
        , Steps
            [ { expression = "Stack.pop (Stack.push 7 Empty)"
              , because = "Pipes are only notation: `x |> f` means `f x`."
              }
            , { expression = "Stack.pop (Push 7 Empty)"
              , because = "Replace the call to `push` by its body, with `7` for `x` and `Empty` for `s`."
              }
            , { expression = """
case Push 7 Empty of
    Empty ->
        Nothing

    Push x rest ->
        Just ( x, rest )
"""
              , because = "Replace the call to `pop` by its body."
              }
            , { expression = "Just ( 7, Empty )"
              , because = "Take the branch whose pattern matches. Nothing is left to run."
              }
            ]
        , Para "That is **evaluation**: replace a call by the body of the function, pick the `case` branch that matches, and repeat until there is nothing left to do. Three steps got us from the expression to its result."
        , Picture Figures.runByHand
        , Para "Elm functions are pure, so every line above equals the line before it, always and everywhere. Whatever is true of `Just ( 7, Empty )` is true of the expression we started with. Every proof in this course leans on that."
        ]
    , check =
        Answer
            [ { ask = "Evaluate `Empty |> Stack.push 1 |> Stack.push 2 |> Stack.pop` on paper. What is left at the end?"
              , shows = Bare
              , options =
                    [ { text = "`Just ( 1, Push 2 Empty )`"
                      , correct = False
                      , why = "`pop` returns the top, and the top is whatever was pushed last."
                      }
                    , { text = "`Just ( 2, Empty )`"
                      , correct = False
                      , why = "`rest` is the whole stack under the top, and `1` is still in it."
                      }
                    , { text = "`Just ( 2, Push 1 Empty )`"
                      , correct = True
                      , why = "The last push put `2` on top, and `rest` is everything under it."
                      }
                    , { text = "`Nothing`"
                      , correct = False
                      , why = "`Nothing` is the `Empty` branch. This stack has two elements."
                      }
                    ]
              }
            ]
    }


refl : Lesson
refl =
    { teaches = [ "`refl`", "`compute`", "reflexiv", "normal form" ]
    , blocks =
        [ Para "In _Running code by hand_ you evaluated `Empty |> Stack.push 7 |> Stack.pop` and were left with `Just ( 7, Empty )`. So the claim below is true, and you know exactly why: both sides come down to the same thing. That is already a proof, and elm-prove has a word for it."
        , Run
            (Kit.onStack "refl-first" [ "claim", "equal", "refl" ]
                |> Kit.code """
popAfterPush : Proof
popAfterPush =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.pop)
            (Just ( 7, Empty ))
        )
        refl
"""
                |> Kit.expecting [ Verifies "popAfterPush" ]
            )
        , Named "refl" "Short for **reflexivity**, the rule that everything equals itself. Evaluate both sides and the claim reads `Just ( 7, Empty ) == Just ( 7, Empty )`: a thing equal to itself, with nothing left to argue. So as a reason `refl` says: _evaluate both sides and they come out identical_. **Verified** means the prover checked that reason and accepts it."
        , Picture Figures.bothSides
        , Para "Three more attempts, to see where the edges are:"
        , Run
            (Kit.onStack "refl-edges" [ "claim", "compute", "equal", "refl" ]
                |> Kit.code """
wrongTop : Proof
wrongTop =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.pop)
            (Just ( 8, Empty ))
        )
        refl


threeSteps : Proof
threeSteps =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.pop)
            (Just ( 7, Empty ))
        )
        (compute 3)


twoSteps : Proof
twoSteps =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.pop)
            (Just ( 7, Empty ))
        )
        (compute 2)
"""
                |> Kit.expecting
                    [ Fails "wrongTop" "Linear normal forms differ: (Just ( 7, Stack.Empty )) /= (Just ( 8, Stack.Empty ))"
                    , Verifies "threeSteps"
                    , Fails "twoSteps" "compute exhausted its explicit reduction budget"
                    ]
            )
        , Points
            [ "`wrongTop` is false, and the prover shows what each side came down to. A **normal form** is what is left of an expression when nothing more can be simplified. _Linear_ only says that sums were tidied up on the way. `/=` is Elm's _not equal_."
            , "`compute n` is `refl` with a meter: evaluate, but stop after `n` steps on each side. You counted three steps by hand, so `compute 3` is enough and `compute 2` runs out. The prover's word for one such step is a _reduction_."
            ]
        , Picture Figures.threeAttempts
        ]
    , check =
        Solve
            (Kit.onStack "refl-size" [ "claim", "equal", "refl", "todo" ]
                |> Kit.task "This claim is false as written. Work out the right number, by hand or by putting `refl` where the `todo` is and reading the message. Then prove it."
                |> Kit.code """
sizeOfTwo : Proof
sizeOfTwo =
    claim
        (equal
            (Empty |> Stack.push 1 |> Stack.push 2 |> Stack.size)
            0
        )
        todo
"""
                |> Kit.solveBySwapping [ ( "            0\n", "            2\n" ), ( "        todo", "        refl" ) ]
                |> Kit.mustRepair [ "sizeOfTwo" ]
                |> Kit.expecting [ Fails "sizeOfTwo" "Unfinished proof hole" ]
                |> Kit.hints
                    [ "By hand: `push` twice gives a stack of two elements, and `size` counts them."
                    , "With `refl` as the reason the message ends in `2 /= 0`. The `2` is what the left side evaluated to, and the `0` is the number the claim gave."
                    ]
            )
    }


unknowns : Lesson
unknowns =
    { teaches = [ "symbolic" ]
    , blocks =
        [ Para "`refl` proved a claim about `7` and `Empty`. Now look at the evaluation again: not one step cared that the element was `7`. Put a parameter `x` in its place and a parameter `s` for the stack, and every step still goes through:"
        , Steps
            [ { expression = "Stack.pop (Stack.push x s)"
              , because = "`x` and `s` are unknown. All we have is their types."
              }
            , { expression = "Stack.pop (Push x s)"
              , because = "`push` never looks at its arguments. Its body is the same whatever they are."
              }
            , { expression = "Just ( x, s )"
              , because = "`pop` only needs to see the constructor on top, and that is `Push` whatever `x` and `s` turn out to be."
              }
            ]
        , Picture Figures.runWithNames
        , Run
            (Kit.onStack "unknowns-first" [ "claim", "equal", "refl" ]
                |> Kit.code """
popAfterPush : a -> Stack a -> Proof
popAfterPush x s =
    claim
        (equal
            (s |> Stack.push x |> Stack.pop)
            (Just ( x, s ))
        )
        refl
"""
                |> Kit.expecting
                    [ Verifies "popAfterPush"
                    , GoalIs "popAfterPush" "(∀x : a. (∀s : Stack.Stack(a). (Stack.pop ((Stack.push x) s)) == (Just ( x, s ))))"
                    ]
            )
        , Para "One evaluation, and the claim holds for every element and every stack, because the evaluation never asked which ones they were. Running code on names instead of values is called **symbolic evaluation**. It is the engine under every proof here."
        , Para "Compare that with the test from _Tests vs proofs_: same code, same amount of work, and infinitely more inputs covered."
        ]
    , check =
        Solve
            (Kit.onStack "unknowns-peek" [ "claim", "equal", "refl", "todo" ]
                |> Kit.task "State and prove: for every element `x` and every stack `s`, peeking at `s |> Stack.push x` gives `Just x`."
                |> Kit.code """
peekAfterPush : a -> Stack a -> Proof
peekAfterPush x s =
    claim (equal x x) todo
"""
                |> Kit.solution """
peekAfterPush : a -> Stack a -> Proof
peekAfterPush x s =
    claim (equal (s |> Stack.push x |> Stack.peek) (Just x)) refl
"""
                |> Kit.mustProve [ "peekAfterPush" ]
                |> Kit.hints
                    [ "The statement has the same shape as `popAfterPush` above, with `Stack.peek` and `Just x`."
                    , "The reason is the same too: `peek` sees a `Push` on top and never has to ask what `x` or `s` are."
                    ]
            )
    }


stuck : Lesson
stuck =
    { teaches = [ "stuck" ]
    , blocks =
        [ Para "Symbolic evaluation worked because `pop` could see a `Push` on top. Here is a claim where it cannot see enough: appending `Empty` to any stack gives that stack back. Guess what `refl` will do, then run it."
        , Run
            (Kit.onStack "stuck-first" [ "claim", "equal", "refl" ]
                |> Kit.code """
appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (Stack.append s Empty) s) refl
"""
                |> Kit.expecting [ Fails "appendEmpty" "Linear normal forms differ: ((Stack.append s) Stack.Empty) /= s" ]
                |> Kit.manual
            )
        , Para "The left side is still `Stack.append s Empty`. The prover got nowhere, and `append` shows why:"
        , Code """
append : Stack a -> Stack a -> Stack a
append a b =
    case a of
        Empty ->
            b

        Push x rest ->
            Push x (append rest b)
"""
        , Para "`append` begins by asking what its first argument is. In `Stack.append Empty s` it sees `Empty` and takes the first branch. In `Stack.append s Empty` it sees `s`, which could be either, so no branch can be chosen. Evaluation is **stuck**."
        , Picture Figures.noBranch
        , Para "A stuck spot is printed in one of two ways. A recursive function such as `append` stays as the call: `Stack.append s Empty`. Any other function is opened up to the `case` that could not pick a branch, with the branches left out: `s |> Stack.pop` prints as `(case s of ...)`. Either way, read inwards to the innermost name. That is the unknown everything is waiting for."
        , Picture Figures.readInwards
        , Para "Stuck does not mean false. This claim is true. It means evaluation alone is not enough, and the skills above this one are the ways to get moving again."
        ]
    , check =
        Answer
            [ { ask = "`x`, `s` and `b` are unknown. Which of these get stuck? Tick every one."
              , shows = Bare
              , options =
                    [ { text = "`Stack.append Empty s`"
                      , correct = False
                      , why = "The `case` in `append` looks at `Empty`, which is known. It evaluates to `s`."
                      }
                    , { text = "`s |> Stack.pop`"
                      , correct = True
                      , why = "`pop` has to know whether `s` is `Empty` or a `Push`, and it cannot."
                      }
                    , { text = "`not b`"
                      , correct = True
                      , why = "`not` has to know whether `b` is `True` or `False`."
                      }
                    , { text = "`s |> Stack.push x |> Stack.peek`"
                      , correct = False
                      , why = "By the time `peek` looks, there is a `Push` on top. It evaluates to `Just x`."
                      }
                    ]
              }
            ]
    }


cases : Lesson
cases =
    { teaches = [ "case analysis" ]
    , blocks =
        [ Para "`not b` is stuck because the prover does not know which `Bool` it has. But there are only two. If a claim holds when `b` is `True`, and holds when `b` is `False`, then it holds for every `b`. You write that shape in Elm every day:"
        , Run
            (Kit.onlyProofs "cases-first" [ "claim", "equal", "refl" ]
                |> Kit.code """
notTwice : Bool -> Proof
notTwice b =
    case b of
        True ->
            claim (equal (b |> not |> not) b) refl

        False ->
            claim (equal (b |> not |> not) b) refl
"""
                |> Kit.expecting
                    [ Verifies "notTwice"
                    , GoalIs "notTwice" "(∀b : Bool. (Basics.not (Basics.not b)) == b)"
                    ]
            )
        , Para "Splitting a proof by constructor is called **case analysis**. Each branch states the same claim, and inside a branch the prover knows which constructor it is in: in the `False` branch it reads the claim as `not (not False) == False`, and that is plain evaluation again."
        , Picture Figures.bothBranches
        , Para "The goal did not change. It still says _for every_ `b`. What changed is the reason: two small proofs in place of one that got stuck."
        , Para "Like the Elm compiler, the prover insists on every constructor. Delete the `False` branch, run it, and the file is refused as non-exhaustive: a proof that skips a case proves nothing."
        ]
    , check =
        Solve
            (Kit.onLedger "cases-ledger" [ "claim", "equal", "refl" ]
                |> Kit.task "The `OperationLedger.elm` tab holds a small state machine. A `Status` is `Queued`, `Running`, `Finished` or `Cancelled`. `applyEvent ev st` is the status after event `ev` arrives, and `isTerminal st` is `True` for `Finished` and `Cancelled`. Claim: after the event `ClearHistory`, every status is terminal. Evaluation is stuck on `st`. Get it moving with a case analysis on `st`."
                |> Kit.code """
clearHistoryRetires : Status -> Proof
clearHistoryRetires st =
    claim (equal (st |> applyEvent ClearHistory |> isTerminal) True) refl
"""
                |> Kit.solution """
clearHistoryRetires : Status -> Proof
clearHistoryRetires st =
    case st of
        Queued ->
            claim (equal (st |> applyEvent ClearHistory |> isTerminal) True) refl

        Running ->
            claim (equal (st |> applyEvent ClearHistory |> isTerminal) True) refl

        Finished ->
            claim (equal (st |> applyEvent ClearHistory |> isTerminal) True) refl

        Cancelled ->
            claim (equal (st |> applyEvent ClearHistory |> isTerminal) True) refl
"""
                |> Kit.mustProve [ "clearHistoryRetires" ]
                |> Kit.hints
                    [ "Start with `case st of`, then one branch each for `Queued`, `Running`, `Finished` and `Cancelled`."
                    , "Every branch holds the same line: the `claim` you started with, `refl` included."
                    ]
            )
    }


rewrite : Lesson
rewrite =
    { teaches = [ "`rewrite`", "lemma" ]
    , blocks =
        [ Para "`notTwice` is proved. So `not (not b) == b` is now a fact you own, for any `b` you care to hand it. Here is a second claim that could use it: three `not`s are the same as one."
        , Run
            (Kit.onlyProofs "rewrite-first" [ "claim", "equal", "refl", "rewrite" ]
                |> Kit.code """
notTwice : Bool -> Proof
notTwice b =
    case b of
        True ->
            claim (equal (b |> not |> not) b) refl

        False ->
            claim (equal (b |> not |> not) b) refl


notThrice : Bool -> Proof
notThrice b =
    claim (equal (b |> not |> not |> not) (b |> not))
        (rewrite (notTwice b) refl)
"""
                |> Kit.expecting
                    [ Verifies "notTwice"
                    , Verifies "notThrice"
                    , GoalIs "notThrice" "(∀b : Bool. (Basics.not (Basics.not (Basics.not b))) == (Basics.not b))"
                    ]
            )
        , Para "A proof with parameters is a function. Writing `notTwice b` inside another proof hands you the fact `not (not b) == b` for that `b`. Still nothing runs: the prover reads it as _use that claim here_."
        , Named "rewrite" "`rewrite fact reason` is find and replace: find the left side of `fact` inside the goal, put its right side there, then give `reason` for what is left."
        , Picture Figures.findReplace
        , Compare [ "Reason so far", "What is left to prove" ]
            [ [ "none yet", "`not (not (not b)) == not b`" ]
            , [ "`rewrite (notTwice b)`", "`not b == not b`" ]
            , [ "`refl`", "nothing" ]
            ]
        , Para "A proved claim used as a step in another proof is called a **lemma**. Big proofs are built from small lemmas the way big programs are built from small functions, and for the same reason: you solve each problem once."
        ]
    , check =
        Solve
            (Kit.onlyProofs "rewrite-four" [ "claim", "equal", "refl", "rewrite", "todo" ]
                |> Kit.task "Four `not`s do nothing. A second case analysis would prove it, but that work is already done: prove it with `notTwice` as your lemma. One `rewrite` is not enough: run it with `todo` after the first one to see what is left."
                |> Kit.code """
notTwice : Bool -> Proof
notTwice b =
    case b of
        True ->
            claim (equal (b |> not |> not) b) refl

        False ->
            claim (equal (b |> not |> not) b) refl


notFour : Bool -> Proof
notFour b =
    claim (equal (b |> not |> not |> not |> not) b) todo
"""
                |> Kit.solveBySwapping
                    [ ( "    claim (equal (b |> not |> not |> not |> not) b) todo"
                      , "    claim (equal (b |> not |> not |> not |> not) b)\n        (rewrite (notTwice b) (rewrite (notTwice b) refl))"
                      )
                    ]
                |> Kit.mustProveUsing [ "notFour" ] [ "rewrite" ]
                |> Kit.hints
                    [ "`rewrite (notTwice b) todo` leaves `not (not b) == b`. That is `notTwice b` once more."
                    , "The reason after a `rewrite` can be another `rewrite`: `rewrite (notTwice b) (rewrite (notTwice b) refl)`."
                    ]
            )
    }


induction : Lesson
induction =
    { teaches = [ "induct", "structural" ]
    , blocks =
        [ Para "`Stack.append s Empty == s` is still unproved. You know the cure for a stuck `s`: case analysis. The `Empty` branch is plain `refl`. Look at what the prover says about the `Push` branch:"
        , Run
            (Kit.onStack "induction-first" [ "claim", "equal", "refl", "rewrite", "todo" ]
                |> Kit.code """
appendEmpty : Stack a -> Proof
appendEmpty s =
    case s of
        Empty ->
            claim (equal (Stack.append s Empty) s) refl

        Push x rest ->
            claim (equal (Stack.append s Empty) s) todo
"""
                |> Kit.expecting
                    [ Fails "appendEmpty" "- ((Stack.append rest) Stack.Empty) == rest"
                    , GoalIs "appendEmpty" "(∀s : Stack.Stack(a). ((Stack.append s) Stack.Empty) == s)"
                    ]
            )
        , Para "Evaluating the left side turns the goal into `Push x (Stack.append rest Empty) == Push x rest`, and then it sticks on `Stack.append rest Empty`. That is our own claim again, for the smaller stack `rest`. And look under `Hypotheses`: the prover is offering exactly that fact."
        , Para "Leaning on a claim for a smaller piece while proving it for the bigger one is **induction**, and the fact on offer is the **induction hypothesis**. It is recursion, for proofs. Write it as a call to the proof itself: put `rewrite (appendEmpty rest) refl` where the `todo` is, and run."
        , Picture Figures.oneBlockLower
        , Para "This is not circular, for the same reason a recursive function is not an endless loop: `rest` is smaller than `s`. The proof for three elements leans on two, two on one, one on `Empty`, and `Empty` needed no help. Try `appendEmpty s` instead of `appendEmpty rest` and the prover refuses. Its message asks for a _strict structural subterm_: a piece taken out of the argument, like `rest` out of `s`, put where `s` was. A proof may only call itself on one of those. (The _natural predecessor_ in the same message is the same rule for induction over whole numbers, which this course does not use.)"
        , Picture Figures.leansOn
        , Para "One elm-prove detail: a bare `refl` also closes that branch, because `refl` looks through the hypotheses on offer. The `rewrite` says what you mean."
        ]
    , check =
        Solve
            (Kit.onStack "induction-assoc" [ "claim", "equal", "refl", "rewrite", "todo" ]
                |> Kit.task "Appending is associative: it does not matter which two stacks you join first. Prove it. Decide which stack evaluation is stuck on, do a case analysis on that one, and `rewrite` with the induction hypothesis in the `Push` branch. In the goal, `∀a : Stack.Stack(a)` uses one letter twice: the first `a` is your stack, the `a` in brackets is the element type from `Stack a`."
                |> Kit.code """
appendAssoc : Stack a -> Stack a -> Stack a -> Proof
appendAssoc a b c =
    claim
        (equal
            (Stack.append (Stack.append a b) c)
            (Stack.append a (Stack.append b c))
        )
        todo
"""
                |> Kit.solution """
appendAssoc : Stack a -> Stack a -> Stack a -> Proof
appendAssoc a b c =
    case a of
        Empty ->
            claim
                (equal
                    (Stack.append (Stack.append a b) c)
                    (Stack.append a (Stack.append b c))
                )
                refl

        Push x rest ->
            claim
                (equal
                    (Stack.append (Stack.append a b) c)
                    (Stack.append a (Stack.append b c))
                )
                (rewrite (appendAssoc rest b c) refl)
"""
                |> Kit.mustProveUsing [ "appendAssoc" ] [ "rewrite" ]
                |> Kit.hints
                    [ "`append` does its `case` on its first argument. On both sides, the first stack it has to look at is `a`."
                    , "Wrap the claim in `case a of`, with an `Empty` branch and a `Push x rest` branch. Both branches state the same claim."
                    , "In the `Push` branch the smaller piece is `rest`: `rewrite (appendAssoc rest b c) refl`."
                    ]
            )
    }


arithmetic : Lesson
arithmetic =
    { teaches = [ "`omega`" ]
    , blocks =
        [ Para "Here is a claim that no amount of evaluation can prove: `a + 0 == a`, for every integer `a`. There is no function body to open and no `case` to pick. `+` on an unknown number has nothing to run."
        , Run
            (Kit.onStack "arithmetic-first" [ "claim", "compute", "equal", "omega" ]
                |> Kit.code """
byRunning : Int -> Proof
byRunning a =
    claim (equal (a + 0) a) (compute 20)


byLaw : Int -> Proof
byLaw a =
    claim (equal (a + 0) a) omega


sizeAfterPush : a -> Stack a -> Proof
sizeAfterPush x s =
    claim (equal (s |> Stack.push x |> Stack.size) (Stack.size s + 1)) omega
"""
                |> Kit.expecting
                    [ Fails "byRunning" "compute exhausted its explicit reduction budget"
                    , Verifies "byLaw"
                    , Verifies "sizeAfterPush"
                    ]
            )
        , Para "Do not read `byRunning`'s message as _try a bigger number_. `compute` says this whenever the two sides still differ when it stops, and here it stopped at once: there was nothing to run."
        , Para "You never believed `a + 0 == a` because you ran it. You believe it because it is a law of the integers, true of every number at once. That is a different kind of reason, and it has its own word."
        , Named "omega" "`omega` says: _this follows from the laws of integers_. It handles `+`, `-`, whole-number constants and the comparisons `<`, `<=`, `>`, `>=`. The name comes from the Omega test, a classic procedure for exactly this kind of sum."
        , Picture More.lawOnTheLine
        , Points
            [ "It evaluates what it can first. In `sizeAfterPush` the push is run, and what is left, `Stack.size s`, is treated as one unknown integer."
            , "It does not multiply. `a * b == b * a` is true, and `omega` gives up on it."
            , "elm-prove's `refl` quietly tries `omega` as well. `compute` is the one that only ever evaluates."
            ]
        , Picture More.sizeAsASum
        ]
    , check =
        Answer
            [ { ask = "`a` and `b` are unknown integers. Which of these can `omega` prove? Tick every one."
              , shows = Bare
              , options =
                    [ { text = "`a * b == b * a`"
                      , correct = False
                      , why = "True, but `omega` does not do multiplication."
                      }
                    , { text = "`(a + b) - b == a`"
                      , correct = True
                      , why = "Only `+` and `-`: a law of integers."
                      }
                    , { text = "`a + 1 == a`"
                      , correct = False
                      , why = "That one is false. No reason can prove it."
                      }
                    , { text = "`a + b == b + a`"
                      , correct = True
                      , why = "Addition can be done in either order. That is one of the laws."
                      }
                    , { text = "`a < a + 1` is `True`"
                      , correct = True
                      , why = "Comparisons are in its range."
                      }
                    ]
              }
            ]
    }


notFalse : Lesson
notFalse =
    { teaches = [ "counterexample" ]
    , blocks =
        [ Para "Three claims about integers. Guess which ones the prover accepts, then run them."
        , Run
            (Kit.onlyProofs "not-false-first" [ "claim", "equal", "omega", "refl" ]
                |> Kit.code """
plusOne : Int -> Proof
plusOne a =
    claim (equal (a + 1) a) omega


twice : Int -> Proof
twice a =
    claim (equal (a + a) (2 * a)) omega


plusOneBreaks : Proof
plusOneBreaks =
    claim (equal (0 + 1 == 0) False) refl
"""
                |> Kit.expecting
                    [ Fails "plusOne" "Linear normal forms differ: (a + 1) /= a"
                    , Fails "twice" "Linear normal forms differ: (a + a) /= (2 * a)"
                    , Verifies "plusOneBreaks"
                    ]
                |> Kit.manual
            )
        , Para "`plusOne` is false. `twice` is true for every integer, and it was rejected all the same, with the same kind of message, because `omega` does not multiply. From the outside the two failures look alike."
        , Points
            [ "**Verified** means the claim is true."
            , "**Not proved** means the prover found no proof. It does not mean the claim is false."
            ]
        , Para "To show that a claim really is false you prove the opposite, and for that one input is enough. An input that breaks a claim is called a **counterexample**. Here it is `0`: `plusOneBreaks` claims that with `a` as `0` the two sides differ, and `refl` confirms it by evaluation. The `==` inside its `equal` is Elm's own, part of the code being talked about, so the goal shows two."
        , Picture More.notProvedMap
        , Para "So when a proof fails, there are two questions to ask, in this order. Is the claim false? Look for a counterexample. If you cannot find one: which move is the prover missing?"
        ]
    , check =
        Solve
            (Kit.onStack "not-false-witness" [ "claim", "equal", "refl" ]
                |> Kit.task "Somebody claims: appending a stack to itself gives the same stack back. That is false, but `Empty` does not show it. Change `candidate` into a counterexample."
                |> Kit.code """
candidate : Stack Int
candidate =
    Empty


appendToItselfBreaks : Proof
appendToItselfBreaks =
    claim (equal (Stack.append candidate candidate == candidate) False) refl
"""
                |> Kit.solveBySwapping [ ( "candidate =\n    Empty", "candidate =\n    Push 1 Empty" ) ]
                |> Kit.mustProve [ "appendToItselfBreaks" ]
                |> Kit.hints [ "Any stack with something in it will do. Appending it to itself makes it twice as long." ]
            )
    }


hypotheses : Lesson
hypotheses =
    { teaches = []
    , blocks =
        [ Para "In the ledger, `safeStart` starts an operation only if it is queued:"
        , Code """
safeStart : Operation -> Operation
safeStart op =
    if isQueued op then
        startOperation op

    else
        op
"""
        , Para "Claim: `safeStart` does the same as `startOperation`. Stated for every operation it is false: `safeStart` leaves a `Finished` operation alone, and `startOperation` sets it running. Stated with a condition, the very same `refl` goes through:"
        , Run
            (Kit.onLedger "hypotheses-first" [ "claim", "equal", "refl", "when" ]
                |> Kit.code """
alwaysStarts : Operation -> Proof
alwaysStarts op =
    claim (equal (op |> safeStart) (op |> startOperation)) refl


queuedStarts : Operation -> Proof
queuedStarts op =
    when (op |> isQueued)
        (claim (equal (op |> safeStart) (op |> startOperation)) refl)
"""
                |> Kit.expecting
                    [ Fails "alwaysStarts" "Linear normal forms differ: (if (case op.status of ...) then (OperationLedger.startOperation op) else op) /= { op | status = OperationLedger.Running }"
                    , Verifies "queuedStarts"
                    , GoalIs "queuedStarts" "(∀op : {id : String, retries : Int, status : OperationLedger.Status}. ((OperationLedger.isQueued op) == True => (OperationLedger.safeStart op) == (OperationLedger.startOperation op)))"
                    ]
            )
        , Para "In `alwaysStarts` the left side is stuck at the `if`: with `op` unknown, nobody can say whether it is queued."
        , Para "In `queuedStarts` the `when` puts `isQueued op == True` among the hypotheses, and a hypothesis is a fact the prover may use. The `if` is no longer stuck: it takes the `then` branch, and both sides agree."
        , Picture More.hypothesisCard
        , Para "That is the whole trick. A condition costs you something in the statement, because the claim now promises less. It pays you back in the proof, as a fact you get for free."
        , Para "One thing about the printout: `Operation` is a record alias, and the prover prints the record it stands for."
        ]
    , check =
        Solve
            (Kit.onLedger "hypotheses-put" [ "claim", "equal", "refl", "when" ]
                |> Kit.task "This claim is false as it stands, because a queued operation does start. Add the condition that rules those out, and the same `refl` will go through. Write it as `isQueued op == False`. In Elm `op |> isQueued |> not` means the same, but this prover cannot use that form to unstick the `if`. In the goal your condition prints as `((OperationLedger.isQueued op) == False) == True`: your `Bool`, then the `== True` that `when` adds."
                |> Kit.code """
othersStayPut : Operation -> Proof
othersStayPut op =
    claim (equal (op |> safeStart) op) refl
"""
                |> Kit.solution """
othersStayPut : Operation -> Proof
othersStayPut op =
    when (isQueued op == False)
        (claim (equal (op |> safeStart) op) refl)
"""
                |> Kit.mustProve [ "othersStayPut" ]
                |> Kit.expecting [ Fails "othersStayPut" "Linear normal forms differ" ]
                |> Kit.hints
                    [ "The condition goes around the whole claim, the way `when (op |> isQueued)` does in `queuedStarts` above."
                    , "`when (isQueued op == False) ( ... )`, with the `claim` you started with inside the brackets."
                    ]
            )
    }


impossible : Lesson
impossible =
    { teaches = [ "`impossible`", "contradict" ]
    , blocks =
        [ Para "Back to the rule from _Conditions_: once terminal, always terminal. Evaluation is stuck on `st`, so do a case analysis. `Finished` and `Cancelled` go through with `refl`. But what is there to prove about `Queued`?"
        , Run
            (Kit.onLedger "impossible-first" [ "claim", "equal", "impossible", "refl", "todo", "when" ]
                |> Kit.code """
terminalStays : Status -> Event -> Proof
terminalStays st ev =
    when (st |> isTerminal)
        (case st of
            Queued ->
                claim (equal (st |> applyEvent ev |> isTerminal) True) todo

            Running ->
                claim (equal (st |> applyEvent ev |> isTerminal) True) todo

            Finished ->
                claim (equal (st |> applyEvent ev |> isTerminal) True) refl

            Cancelled ->
                claim (equal (st |> applyEvent ev |> isTerminal) True) refl
        )
"""
                |> Kit.expecting [ Fails "terminalStays" "- (OperationLedger.isTerminal OperationLedger.Queued) == True" ]
            )
        , Para "The prover stops at the first hole, the `Queued` one. Read the hypothesis it lists there: `isTerminal Queued == True`. Evaluate its left side and it says `False == True`. That can never hold. The condition of the claim rules this branch out, so there is nothing in it to prove."
        , Named "impossible" "The reason for a branch that cannot happen. It says: _the hypotheses of this branch cannot all be true_. Here one is enough, because it comes down to `False == True`. Facts that cannot all hold together are a **contradiction**, and the prover checks that you really have one."
        , Picture More.ruledOut
        , Para "Put `impossible` where the two `todo`s are, since `Running` is ruled out the same way, and run it again."
        , Para "It is not a way to skip work. Put `impossible` in the `Finished` branch and the prover answers `No contradiction found in local hypotheses` (_local_ means the ones in this branch), because a finished operation is terminal and that case is real."
        ]
    , check =
        Solve
            (Kit.onLedger "impossible-cancel" [ "claim", "equal", "impossible", "refl", "todo", "when" ]
                |> Kit.task "Claim: a status that is not terminal becomes `Cancelled` when `Cancel` arrives. Close every branch with `refl` or `impossible`. The condition uses `not`, the form that _Using a hypothesis_ told you to avoid. Here it is fine: inside a branch `st` is known, so the hypothesis evaluates by itself."
                |> Kit.code """
cancelWorks : Status -> Proof
cancelWorks st =
    when (st |> isTerminal |> not)
        (case st of
            Queued ->
                claim (equal (st |> applyEvent Cancel) Cancelled) todo

            Running ->
                claim (equal (st |> applyEvent Cancel) Cancelled) todo

            Finished ->
                claim (equal (st |> applyEvent Cancel) Cancelled) todo

            Cancelled ->
                claim (equal (st |> applyEvent Cancel) Cancelled) todo
        )
"""
                |> Kit.solution """
cancelWorks : Status -> Proof
cancelWorks st =
    when (st |> isTerminal |> not)
        (case st of
            Queued ->
                claim (equal (st |> applyEvent Cancel) Cancelled) refl

            Running ->
                claim (equal (st |> applyEvent Cancel) Cancelled) refl

            Finished ->
                claim (equal (st |> applyEvent Cancel) Cancelled) impossible

            Cancelled ->
                claim (equal (st |> applyEvent Cancel) Cancelled) impossible
        )
"""
                |> Kit.byHand [ "cancelWorks" ] [ "auto", "simp" ]
                |> Kit.hints
                    [ "Ask of each branch: can a status that is not terminal be this constructor?"
                    , "`Queued` and `Running` are real cases: `refl`. `Finished` is terminal, so the condition rules it out: `impossible`."
                    , "For `Cancelled` both reasons work. The case cannot happen, and the claim would hold in it anyway."
                    ]
            )
    }


bothHalves : Lesson
bothHalves =
    { teaches = [ "`split`", "discharge" ]
    , blocks =
        [ Para "In _Bigger statements_ you stated two facts about `push` as one claim, with `and`. Each half is something `refl` can prove. So hand `refl` the pair:"
        , Run
            (Kit.onStack "split-first" [ "and", "claim", "equal", "refl", "split", "todo" ]
                |> Kit.code """
pushThenLook : a -> Stack a -> Proof
pushThenLook x s =
    claim
        (and
            (equal (s |> Stack.push x |> Stack.peek) (Just x))
            (equal (s |> Stack.push x |> Stack.pop) (Just ( x, s )))
        )
        refl
"""
                |> Kit.expecting [ Fails "pushThenLook" "Cannot discharge non-equality goal by computation" ]
            )
        , Para "`refl` closes one `==`, and this goal is not one. It is two of them, joined by `/\\`. To **discharge** a goal is the prover's phrase for proving it and being done with it."
        , Named "split" "An `and` holds when both halves hold, so its reason is two reasons. `split first second` gives `first` for the left half and `second` for the right half."
        , Picture More.twoHalves
        , Para "Change `refl` to `(split refl refl)` above and run it. Then put `todo` in place of the second `refl`: the hole shows only the right half, because the left one is already dealt with."
        , Para "The two reasons need not be the same. Each half is a goal of its own, and gets whatever reason fits it."
        ]
    , check =
        Solve
            (Kit.onStack "split-three" [ "and", "claim", "equal", "refl", "split", "todo" ]
                |> Kit.task "Three facts in one claim. `and` joins two statements, so the second half here is an `and` again. Give the whole claim a reason."
                |> Kit.code """
threeFacts : a -> Stack a -> Proof
threeFacts x s =
    claim
        (and
            (equal (Empty |> Stack.pop) Nothing)
            (and
                (equal (s |> Stack.push x |> Stack.peek) (Just x))
                (equal (s |> Stack.push x |> Stack.pop) (Just ( x, s )))
            )
        )
        todo
"""
                |> Kit.solveBySwapping [ ( "        todo", "        (split refl (split refl refl))" ) ]
                |> Kit.mustProve [ "threeFacts" ]
                |> Kit.hints
                    [ "Start with `(split refl todo)` and run it. The hole shows what the second half still wants."
                    , "The second half is an `and` too, so its reason is a `split` too: `(split refl (split refl refl))`."
                    ]
            )
    }


auto : Lesson
auto =
    { teaches = [ "`auto`" ]
    , blocks =
        [ Para "By now proving has a rhythm. Evaluate. Take the unknown apart when stuck. Use the hypotheses. Reach for the integer laws. Close the branches that cannot happen. For a lot of claims that rhythm is so mechanical that a program can do it."
        , Run
            (Kit.onLedger "auto-first" [ "auto", "claim", "equal", "when" ]
                |> Kit.code """
terminalStays : Status -> Event -> Proof
terminalStays st ev =
    when (st |> isTerminal)
        (claim (equal (st |> applyEvent ev |> isTerminal) True) auto)
"""
                |> Kit.expecting [ Verifies "terminalStays" ]
            )
        , Named "auto" "`auto` searches for a proof using the moves you know: evaluation, case analysis on whatever is stuck, induction, hypotheses, `omega`, contradictions. It either comes back with a complete proof or says `Auto could not prove`."
        , Picture More.searchFindsProof
        , Para "That was the whole case analysis from _Impossible cases_, all four branches of it, found for you. Now two claims from _Induction_:"
        , Run
            (Kit.onStack "auto-induct" [ "auto", "claim", "equal" ]
                |> Kit.code """
appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (Stack.append s Empty) s) auto


appendAssoc : Stack a -> Stack a -> Stack a -> Proof
appendAssoc a b c =
    claim
        (equal
            (Stack.append (Stack.append a b) c)
            (Stack.append a (Stack.append b c))
        )
        auto
"""
                |> Kit.expecting [ Verifies "appendEmpty", Fails "appendAssoc" "Auto could not prove" ]
            )
        , Para "`auto` does try induction: `appendEmpty` goes through. On `appendAssoc` it gives up. With one `append` inside another, the search does not find that `a` is the stack to take apart."
        , Para "Do that one step yourself and keep `auto` for the rest: wrap the second claim in `case a of`, with an `Empty` branch and a `Push x rest` branch, and give `auto` as the reason in both. Choosing `a` was the one step it could not find."
        , Picture More.yourMove
        , Para "A search that gives up has told you nothing about the claim (remember _Unproved is not false_). It only tells you that the next move is yours."
        ]
    , check =
        Solve
            (Kit.onStack "auto-size" [ "auto", "claim", "equal", "omega", "refl", "rewrite" ]
                |> Kit.task "`auto` gives up on this one: the size of two appended stacks is the sum of their sizes. Take over. Decide which stack to take apart, do the case analysis yourself, and hand both branches back to `auto`."
                |> Kit.code """
sizeAppend : Stack a -> Stack a -> Proof
sizeAppend a b =
    claim
        (equal
            (Stack.append a b |> Stack.size)
            (Stack.size a + Stack.size b)
        )
        auto
"""
                |> Kit.solution """
sizeAppend : Stack a -> Stack a -> Proof
sizeAppend a b =
    case a of
        Empty ->
            claim
                (equal
                    (Stack.append a b |> Stack.size)
                    (Stack.size a + Stack.size b)
                )
                auto

        Push x rest ->
            claim
                (equal
                    (Stack.append a b |> Stack.size)
                    (Stack.size a + Stack.size b)
                )
                auto
"""
                |> Kit.byHand [ "sizeAppend" ] [ "induct", "simp" ]
                |> Kit.expecting [ Fails "sizeAppend" "Auto could not prove" ]
                |> Kit.hints
                    [ "Which stack does `append` do its `case` on? Do your case analysis on that one."
                    , "Wrap the claim in `case a of`, with an `Empty` branch and a `Push x rest` branch. Both branches state the same claim, with `auto` as the reason."
                    ]
            )
    }


proveIt : Lesson
proveIt =
    { teaches = []
    , blocks =
        [ Para "That is the toolbox for claims built from `equal`, `and` and `when`, and it covers every `claim` in the repo's example projects. The `Proof` module holds more reasons than these, and you will not need them here. Faced with a claim nobody has proved for you, reach for the toolbox in this order:"
        , Points
            [ "**State it**, run it with `todo`, and read the goal back."
            , "**Try evaluation first**: `refl`. If it fails, the message shows what each side got stuck on."
            , "**Before you reach for more**: could the claim be false? Look for a counterexample. If you find one, the claim needs a condition: add it with `when`, and use it as a hypothesis."
            , "**Stuck on an unknown** of a custom type: case analysis on it. If the type is recursive, expect to need the induction hypothesis."
            , "**Stuck on something you already have a fact about**, a lemma or the induction hypothesis: `rewrite` with it."
            , "**Left with numbers**: `omega`."
            , "**A branch the condition rules out**: `impossible`."
            , "**Two facts in one claim**, joined by `and`: `split`, and start again on each half."
            ]
        , Para "`auto` is a shortcut through that list, not a replacement for it. When it fails, the list is how you find out why."
        , Picture More.toolbox
        ]
    , check =
        Solve
            (Kit.onStack "prove-it" [ "claim", "equal", "omega", "refl", "rewrite", "todo" ]
                |> Kit.with double "import Double" [ "claim", "equal", "omega", "refl", "rewrite", "todo" ]
                |> Kit.task "`Double.double`, in the `Double.elm` tab, repeats every element of a stack. State and prove: the size of `s |> Double.double` is `Stack.size s + Stack.size s`. There is no `auto` here: this one is yours. In the `Push` branch a bare `refl` would get through and hide the steps this lesson is about, so write them out."
                |> Kit.code """
doubleSize : Stack a -> Proof
doubleSize s =
    claim (equal s s) todo
"""
                |> Kit.solution """
doubleSize : Stack a -> Proof
doubleSize s =
    case s of
        Empty ->
            claim
                (equal
                    (s |> Double.double |> Stack.size)
                    (Stack.size s + Stack.size s)
                )
                refl

        Push x rest ->
            claim
                (equal
                    (s |> Double.double |> Stack.size)
                    (Stack.size s + Stack.size s)
                )
                (rewrite (doubleSize rest) omega)
"""
                |> Kit.mustProveUsing [ "doubleSize" ] [ "rewrite" ]
                |> Kit.hints
                    [ "Statement first: `equal (s |> Double.double |> Stack.size) (Stack.size s + Stack.size s)`. Run it with `todo` and compare with the goal asked for."
                    , "`double` does a `case` on `s`, so evaluation is stuck on `s`. Do a case analysis on it, and put `todo` in the `Push` branch to see the induction hypothesis."
                    , "In the `Push` branch: `rewrite (doubleSize rest) omega`. The rewrite uses the hypothesis, and what is left is a sum."
                    ]
            )
    }


double : Engine.File
double =
    { path = "src/Double.elm"
    , content = """module Double exposing (double)

import Stack exposing (Stack(..))


double : Stack a -> Stack a
double s =
    case s of
        Empty ->
            Empty

        Push x rest ->
            Push x (Push x (double rest))
"""
    }
