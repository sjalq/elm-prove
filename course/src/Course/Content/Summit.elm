module Course.Content.Summit exposing (understand)

{-| The top of the tree: everything at once, on one real run.
-}

import Course.Content.Kit as Kit
import Course.Figures.Summit as Figures
import Course.Skill exposing (Block(..), Check(..), Exhibit(..), Extra(..), Lesson)


understand : Lesson
understand =
    { teaches = []
    , blocks =
        [ Para "That is the whole tree. Here is a real run, on the ledger example in this repo. Follow one row of it from end to end, through all four branches."
        , Transcript "elm-prove check examples/ledger --spec" """
elm-prove check: PASS (5/5 verified, 5 Spec.Theorem) [exact (mathematical Int)]
  [OK]   OperationLedgerProofs.finishedStaysTerminal [theorem] (2 nodes, 9 spec steps)
  [OK]   OperationLedgerProofs.cancelledStaysTerminal [theorem] (2 nodes, 9 spec steps)
  [OK]   OperationLedgerProofs.terminalStaysTerminal [theorem] (29 nodes, 71 spec steps)
  [OK]   OperationLedgerProofs.clearHistoryAlwaysRetires [theorem] (7 nodes, 55 spec steps)
  [OK]   OperationLedgerProofs.startRequiresQueued @ OperationLedger.safeStart#1 [requires] (3 nodes, 3 spec steps)
"""
        , Points
            [ "**State it.** `terminalStaysTerminal` is one sentence in Elm: for every status and every event, if the status is terminal, it is still terminal after the event."
            , "**Prove it.** `auto` found the proof: split on the status, run the code in each case, and throw out the two cases the condition rules out."
            , "**Fine print.** The brackets say which integers it was checked for. The last row is the contract on `startOperation`, checked at its one call."
            , "**Trust it.** The proof was written down as 29 certificate nodes. They unpacked into 71 kernel rules, the kernel took each one through `step`, and the last theorem was the goal with nothing assumed. That is the `[OK]`."
            ]
        , Picture Figures.oneRow
        , Para "What that `[OK]` leans on, above all: the kernel, the reading of your code, and whether the sentence says what you meant."
        , Label "Where to go from here"
        , Points
            [ "Run it yourself, from the root of the repo: `npm run build` once, then `node bin/elm-prove.js check examples/stack`."
            , "Break something. Change `Stack.pop` and watch which claims fall."
            , "Add a claim of your own to `examples/stack/proofs/StackProofs.elm`."
            , "Then your own code. Put a `proofs` folder next to `src`, and name what the proofs need instead of the whole app: `elm-prove check proofs src/Ledger.elm`. A module that imports `Html`, or anything else the prover cannot read, stops the run. For `elm make` and your editor, list `proofs` and the library's `src` folder under `source-directories`, the way `examples/stack/elm.json` does."
            ]
        ]
    , check =
        Both
            (Kit.onLedger "summit" [ "auto", "claim", "equal", "impossible", "refl", "todo", "when" ]
                |> Kit.task "One last rule of the ledger, in English: **a terminal status never changes, whatever event arrives.** The first two rows of the run above say it for `Finished` and for `Cancelled`, one status at a time. State it once, for every terminal status, and prove it."
                |> Kit.code """
terminalFrozen : Status -> Event -> Proof
terminalFrozen st ev =
    claim (equal True True) todo
"""
                |> Kit.solution """
terminalFrozen : Status -> Event -> Proof
terminalFrozen st ev =
    when (st |> isTerminal)
        (claim (equal (st |> applyEvent ev) st) auto)
"""
                |> Kit.mustProve [ "terminalFrozen" ]
                |> Kit.extra GoalOnRequest
                |> Kit.hints
                    [ "State it first, with `todo` as the reason, and read the goal back. _Terminal_ is a condition, and _never changes_ compares the status after the event with the status before it."
                    , "`when (st |> isTerminal) (claim (equal (st |> applyEvent ev) st) todo)` states it. Now the proof: the search can do this one, or do it by hand with a `case` on `st`."
                    , "By hand: `Queued` and `Running` are ruled out by the condition, and the other two branches are plain evaluation."
                    ]
            )
            [ { ask = "The run above says `[exact (mathematical Int)]`. You are about to rely on a claim about sums of money in a browser. What do you do first?"
              , shows = Bare
              , options =
                    [ { text = "Run it again with `--target=js`."
                      , correct = True
                      , why = "`exact` means the integers of mathematics. Whether the claim survives JavaScript's numbers is a separate run."
                      }
                    , { text = "Nothing. A PASS covers every target."
                      , correct = False
                      , why = "It covers the target in the brackets, and no other."
                      }
                    , { text = "Add more tests."
                      , correct = False
                      , why = "Tests sample inputs. The open question is which integers the proof was about, and the prover can answer that."
                      }
                    ]
              }
            , { ask = "A colleague says: the proof search is huge, it must have bugs, so I do not believe the PASS. What do you tell them?"
              , shows = Bare
              , options =
                    [ { text = "The kernel has been proved correct, so the search does not matter."
                      , correct = False
                      , why = "Nothing proves the kernel. It is trusted, and kept fixed so that people can read it."
                      }
                    , { text = "The search has been proved correct."
                      , correct = False
                      , why = "It has not, and it does not need to be. Whatever it finds is replayed by the kernel."
                      }
                    , { text = "It probably does have bugs. They cannot cause a wrong PASS, because every proof is replayed by the kernel."
                      , correct = True
                      , why = "Finding and checking are separate, and only the checking is believed."
                      }
                    ]
              }
            ]
    }
