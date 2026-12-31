module Course.Content.Stating exposing (claim, condition, connectives, forEvery, sayIt, testVsProof)

{-| Branch one: say exactly what you mean.
-}

import Course.Content.Kit as Kit
import Course.Figures.Stating as Figures
import Course.Skill exposing (Block(..), Check(..), Exhibit(..), Expectation(..), Extra(..), Lesson)


testVsProof : Lesson
testVsProof =
    { teaches = []
    , blocks =
        [ Para "Here is a small stack. It ships with elm-prove in `examples/stack`, and most of this course is about it:"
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
        , Para "You already know how to check code like this: pick an input, run it, compare."
        , Code """
popAfterPush : Test
popAfterPush =
    test "pop undoes push"
        (\\_ ->
            Empty
                |> Stack.push 7
                |> Stack.pop
                |> Expect.equal (Just ( 7, Empty ))
        )
"""
        , Para "That settles one case: `7` pushed onto an empty stack. What you actually believe is bigger: push _anything_ onto _any_ stack, and `pop` hands both back. No test suite can check that. There are infinitely many stacks and you can only run finitely many tests."
        , Picture Figures.testsSample
        , Label "The idea"
        , Para "Stop running the code on particular inputs. Write down an argument that never mentions a particular input, so it covers every one of them at once. And because a subtly wrong argument is worth nothing, have a program check every step of it."
        , Para "For the stack it goes like this. `push` puts `x` on top of `s`, whatever they are. `pop` takes the top off and hands back both. Neither step asked what `x` or `s` were, so the argument covers every one of them."
        , Picture Figures.pushThenPop
        , Points
            [ "A **claim** is the sentence you want to be sure of."
            , "A **proof** is an argument for it with no gaps. If the claim is about every input, the argument has to cover every input."
            , "**Formal verification** is having a machine check the proof. For Elm code, that machine is elm-prove. This course calls it the prover."
            ]
        ]
    , check =
        Answer
            [ { ask = "Which of these could a finite list of tests settle completely? Tick every one that applies."
              , shows = Bare
              , options =
                    [ { text = "For every stack `s`, joining `s` to an empty stack gives `s` back."
                      , correct = False
                      , why = "There are infinitely many stacks. Tests can only sample them."
                      }
                    , { text = "`Stack.pop Empty` is `Nothing`."
                      , correct = True
                      , why = "One input, so one test settles it."
                      }
                    , { text = "For every `x` and `s`, popping right after pushing `x` onto `s` gives back `x` and `s`."
                      , correct = False
                      , why = "Infinitely many inputs again. This one needs an argument."
                      }
                    , { text = "For both `Bool` values `b`, `not (not b)` is `b`."
                      , correct = True
                      , why = "Two inputs. Two tests cover every case there is."
                      }
                    ]
              }
            ]
    }


claim : Lesson
claim =
    { teaches = [ "`claim`", "`equal`", "`todo`", "`Proof`", "`Prop`", "proposition", "goal", "hypothes" ]
    , blocks =
        [ Para "In elm-prove a claim is ordinary Elm. There is no new syntax, only a handful of functions from a module called `Proof`. Here is the fact from the test, written as a claim. The real prover is compiled into this page and has already run it:"
        , Run
            (Kit.onStack "claim-first" [ "claim", "equal", "todo" ]
                |> Kit.code """
popAfterPush : Proof
popAfterPush =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.pop)
            (Just ( 7, Empty ))
        )
        todo
"""
                |> Kit.expecting
                    [ Fails "popAfterPush" "Unfinished proof hole"
                    , GoalIs "popAfterPush" "(Stack.pop ((Stack.push 7) Stack.Empty)) == (Just ( 7, Stack.Empty ))"
                    ]
            )
        , Para "Read it aloud: I `claim` that these two expressions are `equal`, and my reason is `todo`, which means none yet. Three things are going on:"
        , Points
            [ "`equal a b` is not `a == b`. `==` runs the code and gives a `Bool`. `equal` runs nothing: it builds a _statement_, a value of type `Prop` (short for **proposition**: a sentence that is either true or false). Soon the two sides will hold parameters, and no single run can speak for every value."
            , "`claim statement reason` pairs a statement with the reason you believe it. Its type is `Proof`."
            , "`todo` is the reason you give when you have none. The prover rejects it, but first it reads your claim back to you."
            ]
        , Picture Figures.claimAnatomy
        , Label "Reading the printout"
        , Para "Your statement shows up twice. **GOAL** is the whole claim as the prover read it. **PROVER** is its answer to your reason: a hole where the reason should be, and under `Goal:` what is still to be proved there. For now the two are the same."
        , Points
            [ "A **goal** is a statement still to be proved. It is printed with `==`, but nothing was run: that is how the prover writes `equal`."
            , "Your code is spelled the prover's way: full module names, and every call bracketed one argument at a time, so `Stack.push 7 Empty` becomes `((Stack.push 7) Stack.Empty)`. The pipes are gone, because `x |> f` is only another way to write `f x`."
            , "**Hypotheses** lists facts you are allowed to use. There are none yet."
            ]
        ]
    , check =
        Solve
            (Kit.onStack "claim-peek" [ "claim", "equal", "todo" ]
                |> Kit.task "Change this claim so it says: looking at the top of `Empty |> Stack.push 7` with `Stack.peek` gives `Just 7`. Keep `todo` as the reason. You are stating, not proving yet."
                |> Kit.code """
peekAfterPush : Proof
peekAfterPush =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.pop)
            (Just ( 7, Empty ))
        )
        todo
"""
                |> Kit.solution """
peekAfterPush : Proof
peekAfterPush =
    claim
        (equal
            (Empty |> Stack.push 7 |> Stack.peek)
            (Just 7)
        )
        todo
"""
                |> Kit.mustState [ "peekAfterPush" ]
                |> Kit.hints [ "`Stack.peek` is in the `Stack.elm` tab: it returns `Just` the top element, without the rest of the stack." ]
            )
    }


forEvery : Lesson
forEvery =
    { teaches = [ "∀", "for all" ]
    , blocks =
        [ Para "The claim so far is about `7` and `Empty`. To make it about everything, do what you always do in Elm when a value is not known yet: turn it into a parameter."
        , Run
            (Kit.onStack "for-every-first" [ "claim", "equal", "todo" ]
                |> Kit.code """
popAfterPush : a -> Stack a -> Proof
popAfterPush x s =
    claim
        (equal
            (s |> Stack.push x |> Stack.pop)
            (Just ( x, s ))
        )
        todo
"""
                |> Kit.expecting
                    [ GoalIs "popAfterPush" "(∀x : a. (∀s : Stack.Stack(a). (Stack.pop ((Stack.push x) s)) == (Just ( x, s ))))" ]
            )
        , Para "A function that returns a `Proof` is a claim about **every** value its parameters could take. Nobody ever calls it to run it. The prover reads its source, and treats `x` and `s` as values it knows nothing about except their types."
        , Named "∀" "The goal now starts with a new symbol. `∀` is an upside-down A and reads **for all** (or _for every_). `∀x : a.` means: for every `x` of type `a`, whatever follows the dot holds. You get one `∀` per parameter, in order. `Stack.Stack(a)` is how the prover spells the type `Stack a`."
        , Picture Figures.everyInput
        , Para "Under **PROVER** the `∀`s are gone. By the time the prover reaches your `todo` it has already said _take any_ `x` _and any_ `s`, so what is left to prove is the part after the dots."
        , Para "That single goal already says more than any number of tests."
        ]
    , check =
        Solve
            (Kit.onStack "for-every-append" [ "claim", "equal", "todo" ]
                |> Kit.task "State this: for every stack `s`, appending `Empty` to it gives back `s`. `Stack.append` is in the `Stack.elm` tab."
                |> Kit.code """
appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal s s) todo
"""
                |> Kit.solveBySwapping [ ( "(equal s s)", "(equal (Stack.append s Empty) s)" ) ]
                |> Kit.mustState [ "appendEmpty" ]
                |> Kit.hints
                    [ "`s` comes first, then what gets added after it. Check the order of `append`'s two parameters in the `Stack.elm` tab."
                    , "The left side of `equal` should be `Stack.append s Empty`."
                    ]
            )
    }


condition : Lesson
condition =
    { teaches = [ "`when`", "=>" ]
    , blocks =
        [ Para "The second example module is a ledger of operations. An operation's status is `Queued`, `Running`, `Finished` or `Cancelled`, and four events (`Start`, `Complete`, `Cancel`, `ClearHistory`) move it along. `isTerminal st` is `True` for the last two statuses; `applyEvent ev st` is the status after event `ev`."
        , Picture Figures.ledgerMachine
        , Para "A rule you would want: once terminal, always terminal. Leave out the _once terminal_ and it says: after any event, every status is terminal. That is false. A `Queued` operation that gets `Start` is `Running`. In code you would guard with `if`. In a claim you guard with `when`:"
        , Run
            (Kit.onLedger "condition-first" [ "claim", "equal", "todo", "when" ]
                |> Kit.code """
terminalStays : Status -> Event -> Proof
terminalStays st ev =
    when (st |> isTerminal)
        (claim
            (equal
                (st |> applyEvent ev |> isTerminal)
                True
            )
            todo
        )
"""
                |> Kit.expecting
                    [ GoalIs "terminalStays" "(∀st : OperationLedger.Status. (∀ev : OperationLedger.Event. ((OperationLedger.isTerminal st) == True => (OperationLedger.isTerminal ((OperationLedger.applyEvent ev) st)) == True)))"
                    , Fails "terminalStays" "- (OperationLedger.isTerminal st) == True"
                    ]
            )
        , Named "=>" "`when condition proof` says: the claim only has to hold for inputs where `condition` is `True`. `condition` is an ordinary `Bool`, the thing you would hand to `if`. A `Bool` is not a statement, so the prover makes it one by writing `== True` after it. You did the same by hand inside the claim: `equal (...) True` is how you state that a `Bool` holds. The guard is printed as an arrow: `p => q` reads **if p then q**."
        , Picture Figures.conditionFence
        , Para "Now look at `Hypotheses` in the printout: it is no longer empty, and the `Goal:` above it is only the part after the arrow. Inside the proof the condition is a **hypothesis**, a fact you may use without proving it, because you promised nothing about inputs where it fails."
        ]
    , check =
        Both
            (Kit.onLedger "condition-limit" [ "claim", "equal", "todo", "when" ]
                |> Kit.task "This claim says that no event ever changes a status. That is false: `Start` moves `Queued` to `Running`. Limit it to terminal statuses."
                |> Kit.code """
neverMoves : Status -> Event -> Proof
neverMoves st ev =
    claim (equal (st |> applyEvent ev) st) todo
"""
                |> Kit.solution """
neverMoves : Status -> Event -> Proof
neverMoves st ev =
    when (st |> isTerminal)
        (claim (equal (st |> applyEvent ev) st) todo)
"""
                |> Kit.mustState [ "neverMoves" ]
                |> Kit.hints
                    [ "The guard goes around the whole claim, brackets and all: `when (...) (claim ...)`. Its first argument is an ordinary `Bool`."
                    , "`st |> isTerminal` is `True` for exactly the terminal statuses: `when (st |> isTerminal) (claim (equal (st |> applyEvent ev) st) todo)`."
                    ]
            )
            [ { ask = "For which inputs does `terminalStays` promise nothing at all?"
              , shows = Bare
              , options =
                    [ { text = "When `st` is `Finished` or `Cancelled`."
                      , correct = False
                      , why = "Those are exactly the inputs it is about: the condition holds, so the claim has to hold too."
                      }
                    , { text = "When `st` is `Queued` or `Running`."
                      , correct = True
                      , why = "There `isTerminal st` is `False`, the condition fails, and the claim is silent."
                      }
                    , { text = "When `ev` is `ClearHistory`."
                      , correct = False
                      , why = "The condition does not mention `ev`. The claim covers every event."
                      }
                    , { text = "Never. A claim always promises something."
                      , correct = False
                      , why = "A conditional claim says nothing about inputs that fail its condition."
                      }
                    ]
              }
            ]
    }


connectives : Lesson
connectives =
    { teaches = [ "`and`", "`implies`", "`or`", "/\\", "\\/" ]
    , blocks =
        [ Para "`equal` gives you one statement. Some sentences need more: two facts at once, or one fact that depends on another. Statements join up the way `Bool`s do:"
        , Compare [ "You write", "Printed as", "Read as" ]
            [ [ "`and p q`", "`p /\\ q`", "p and q" ]
            , [ "`or p q`", "`p \\/ q`", "p or q" ]
            , [ "`implies p q`", "`p => q`", "if p then q" ]
            ]
        , Picture Figures.joiners
        , Para "`and` and `or` are `&&` and `||` for statements. `implies` is the arrow from _Conditions_, written between two statements. Here are two claims that each join two statements:"
        , Run
            (Kit.onStack "connectives-first" [ "and", "claim", "equal", "implies", "todo" ]
                |> Kit.code """
pushThenLook : a -> Stack a -> Proof
pushThenLook x s =
    claim
        (and
            (equal (s |> Stack.push x |> Stack.peek) (Just x))
            (equal (s |> Stack.push x |> Stack.pop) (Just ( x, s )))
        )
        todo


noPopNoPeek : Stack a -> Proof
noPopNoPeek s =
    claim
        (implies
            (equal (s |> Stack.pop) Nothing)
            (equal (s |> Stack.peek) Nothing)
        )
        todo
"""
                |> Kit.expecting
                    [ GoalIs "pushThenLook" "(∀x : a. (∀s : Stack.Stack(a). ((Stack.peek ((Stack.push x) s)) == (Just x) /\\ (Stack.pop ((Stack.push x) s)) == (Just ( x, s )))))"
                    , GoalIs "noPopNoPeek" "(∀s : Stack.Stack(a). ((Stack.pop s) == Nothing => (Stack.peek s) == Nothing))"
                    , Fails "noPopNoPeek" "((Stack.pop s) == Nothing => (Stack.peek s) == Nothing)\nHypotheses:\n  (none)"
                    ]
            )
        , Para "`when` and `implies` print the same arrow, but a proof gets different things from them. Look at the second hole: the whole arrow is still the goal, and `Hypotheses` is empty. `when` would have moved the _if_ part there, for the proof to use. So guard your own claims with `when`. You need `implies` to read other people's claims: the proofs elm-prove keeps about itself use it."
        , Para "The `Proof` module has a few more joiners. This course does not need them."
        ]
    , check =
        Solve
            (Kit.onStack "connectives-implies" [ "and", "claim", "equal", "implies", "or", "todo" ]
                |> Kit.task "The claim below says that every stack has size `0`. State this with `implies` instead: for every stack `s`, if popping it gives `Nothing`, then its size is `0`. Both halves are `equal` statements."
                |> Kit.code """
noPopNoSize : Stack a -> Proof
noPopNoSize s =
    claim (equal (s |> Stack.size) 0) todo
"""
                |> Kit.solution """
noPopNoSize : Stack a -> Proof
noPopNoSize s =
    claim
        (implies
            (equal (s |> Stack.pop) Nothing)
            (equal (s |> Stack.size) 0)
        )
        todo
"""
                |> Kit.mustState [ "noPopNoSize" ]
                |> Kit.hints
                    [ "The _if_ part is a statement about `Stack.pop`, the _then_ part a statement about `Stack.size`. `implies` takes them in that order."
                    , "The shape is `claim (implies (equal ...) (equal ...)) todo`, like `noPopNoPeek` above."
                    ]
            )
    }


sayIt : Lesson
sayIt =
    { teaches = []
    , blocks =
        [ Para "Stating is half the job, and it is the half the prover cannot do for you. It proves what you wrote, not what you meant. Here is how that goes wrong. You mean _pop undoes push_, and you write:"
        , Run
            (Kit.onStack "say-it-narrow" [ "claim", "equal", "todo" ]
                |> Kit.code """
popAfterPush : a -> Proof
popAfterPush x =
    claim
        (equal
            (Empty |> Stack.push x |> Stack.pop)
            (Just ( x, Empty ))
        )
        todo
"""
                |> Kit.expecting
                    [ GoalIs "popAfterPush" "(∀x : a. (Stack.pop ((Stack.push x) Stack.Empty)) == (Just ( x, Stack.Empty )))" ]
            )
        , Para "One `∀`, for `x`. `Empty` is still a fixed value, so this says nothing about any other stack. Prove it and you have proved less than you meant, and nothing will warn you."
        , Picture Figures.wroteVsMeant
        , Para "So before you prove anything, read the goal the prover prints and ask:"
        , Points
            [ "Is anything still a fixed value that I meant to be _any_ value? It should be a parameter, with its own `∀`."
            , "Is every condition I had in mind in front of a `=>`?"
            , "Put real values in for the parameters. Does the sentence still say what I mean?"
            ]
        ]
    , check =
        Solve
            (Kit.onLedger "say-it" [ "and", "claim", "equal", "implies", "or", "todo", "when" ]
                |> Kit.task "Three rules of the ledger, in English. State all three. **1.** A cancelled operation stays cancelled, whatever event arrives. **2.** After `ClearHistory`, every status is terminal. **3.** `Start` does nothing to a status that is already terminal. The three proofs start with no parameters. Add the ones each rule needs: call an event `ev` and a status `st`."
                |> Kit.code """
cancelledStays : Proof
cancelledStays =
    claim (equal True True) todo


clearHistoryRetires : Proof
clearHistoryRetires =
    claim (equal True True) todo


startLeavesTerminal : Proof
startLeavesTerminal =
    claim (equal True True) todo
"""
                |> Kit.solution """
cancelledStays : Event -> Proof
cancelledStays ev =
    claim
        (equal
            (Cancelled |> applyEvent ev)
            Cancelled
        )
        todo


clearHistoryRetires : Status -> Proof
clearHistoryRetires st =
    claim
        (equal
            (st |> applyEvent ClearHistory |> isTerminal)
            True
        )
        todo


startLeavesTerminal : Status -> Proof
startLeavesTerminal st =
    when (st |> isTerminal)
        (claim
            (equal
                (st |> applyEvent Start)
                st
            )
            todo
        )
"""
                |> Kit.mustState [ "cancelledStays", "clearHistoryRetires", "startLeavesTerminal" ]
                |> Kit.extra GoalOnRequest
                |> Kit.hints
                    [ "Rule 1 says _whatever event arrives_, so the event is a parameter: `cancelledStays : Event -> Proof`, then `cancelledStays ev =`. The claim compares a status with a status. Which status does it start from, and what happens to it?"
                    , "Rule 2 compares a `Bool` with `True`: apply `ClearHistory` to `st`, then ask `isTerminal`."
                    , "Rule 3 only speaks about terminal statuses. That is a condition: `when (st |> isTerminal) ( ... )` around a claim that `st |> applyEvent Start` equals `st`."
                    ]
            )
    }
