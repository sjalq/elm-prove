module Course.Content.Trusting exposing (assumptions, certificate, findVsCheck, pipeline, replay, rules, selfCheck, theoremType, trustedBase)

{-| Branch four: why a result can be believed. What is checked, by what, and
what is left for you to trust.
-}

import Course.Content.Kit as Kit
import Course.Engine as Engine
import Course.Figures.Trusting as Figures
import Course.Skill exposing (Block(..), Check(..), Exhibit(..), Expectation(..), Extra(..), Lesson)


findVsCheck : Lesson
findVsCheck =
    { teaches = [ "checker" ]
    , blocks =
        [ Para "Two functions about the same thing. One finds the factors of a number. The other checks a pair that somebody else found."
        , Code """
findFactors : Int -> Maybe ( Int, Int )
findFactors n =
    List.range 2 (n - 1)
        |> List.filter (\\a -> modBy a n == 0)
        |> List.head
        |> Maybe.map (\\a -> ( a, n // a ))


isFactoring : Int -> ( Int, Int ) -> Bool
isFactoring n ( a, b ) =
    a > 1 && b > 1 && a * b == n
"""
        , Para "`findFactors` is a search. For 2021027 it tests two million candidates before it can answer `Just ( 1009, 2003 )`. You could make it faster, and the cleverer it gets, the easier it is to get wrong. `isFactoring` is one multiplication and three comparisons. You can see that it is right by reading it."
        , Para "Now the useful part. Suppose `findFactors` has a bug and returns a wrong pair. `isFactoring` says `False`, and nobody is fooled. **A wrong answer from the finder cannot get past the checker.** So only the **checker** has to be right."
        , Picture Figures.findOrCheck
        , Para "elm-prove is built this way. You hand it a _claim_: a statement about your code that should hold for every input. One part searches for a _proof_, an argument that shows it does. That part is clever, and it is allowed to be wrong. Another part checks every proof the search hands over, and only that part decides what counts as proved. It is not small. It is fixed: a cleverer search adds nothing to it."
        ]
    , check =
        Answer
            [ { ask = "The search in elm-prove has a bug and hands over a proof that is wrong. What do you see?"
              , shows = Bare
              , options =
                    [ { text = "The claim shows as proved, and it is wrong."
                      , correct = False
                      , why = "Only the checker decides what counts as proved. It takes nobody's word for it."
                      }
                    , { text = "It depends on how bad the bug is."
                      , correct = False
                      , why = "No bug in the search is bad enough. The check does not depend on how the proof was found."
                      }
                    , { text = "The claim shows as not proved, because the checker refuses the proof."
                      , correct = True
                      , why = "A wrong proof is stopped the way a wrong pair is stopped by `isFactoring`."
                      }
                    ]
              }
            , { ask = "Which part has to be right for a proved claim to mean something?"
              , shows = Bare
              , options =
                    [ { text = "The search."
                      , correct = False
                      , why = "The worst a buggy search can do is fail to find a proof."
                      }
                    , { text = "The checker."
                      , correct = True
                      , why = "That is why it is kept apart from the search, and why it does not grow when the search does."
                      }
                    , { text = "Both, equally."
                      , correct = False
                      , why = "That would be true if the search were believed. It never is."
                      }
                    ]
              }
            ]
    }


rules : Lesson
rules =
    { teaches = [ "inference rule", "kernel" ]
    , blocks =
        [ Para "So what does the checker check? At the bottom, a proof in elm-prove is a numbered list of facts. Each line is made by one rule out of a small fixed set. The part of elm-prove that owns the rules is called the **kernel**. It is the checker of _Finding vs checking_. Run this, and the kernel's list appears under the result:"
        , Run
            (Kit.onStack "rules-first" [ "claim", "equal", "refl" ]
                |> Kit.code popAfterPush
                |> Kit.expecting
                    [ Verifies "popAfterPush"
                    , KernelSteps "popAfterPush" 12
                    ]
                |> Kit.extra ShowKernelSteps
            )
        , Para "Twelve lines, and only five different rules:"
        , Compare [ "Rule", "Needs", "Gives" ]
            [ [ "`Refl`", "Nothing.", "`a == a`. Anything equals itself." ]
            , [ "`StepTotal`", "Nothing.", "`a == b`, where `b` is `a` after one step of evaluation." ]
            , [ "`Trans`", "`a == b` and `b == c`.", "`a == c`." ]
            , [ "`Sym`", "`a == b`.", "`b == a`." ]
            , [ "`ForAllIntro`", "A fact about an unknown `x`.", "The same fact, for every `x`." ]
            ]
        , Picture Figures.ruleBar
        , Para "Now read the _from_ column. Line 2 is `Trans` from lines 0 and 1: it glues one step of evaluation onto the start. Lines 4 and 6 glue on two more. That is your `refl`, spelled out. Lines 7 to 9 do the same for the right side. It needed no steps, so they change nothing. Lines 10 and 11 turn the unknowns `s` and `x` into _for every_."
        , Picture Figures.gluedSteps
        , Para "The _Total_ in `StepTotal` is the prover's word for a function that returns for every input. The rule only steps into those. A call to any other function is stepped by a second rule, `Delta`."
        , Named "inference rule" "Each of these is an **inference rule**: a fixed, mechanical way to get a new fact from facts you already hold. The kernel has a few dozen of them, and nothing else can produce a fact."
        ]
    , check =
        Answer
            [ { ask = "One line of this list would be refused by the kernel. Which one?"
              , shows = Printed """
#  rule       from   fact
0  Refl       -      (2 + 2) == (2 + 2)
1  StepTotal  -      (2 + 2) == 4
2  Trans      0, 1   (2 + 2) == 4
3  Sym        2      4 == (2 + 2)
4  Trans      2, 1   (2 + 2) == 4
"""
              , options =
                    [ { text = "Line 1."
                      , correct = False
                      , why = "`StepTotal` needs nothing, and one step of evaluation does turn `2 + 2` into `4`."
                      }
                    , { text = "Line 3."
                      , correct = False
                      , why = "`Sym` flips line 2. That fits."
                      }
                    , { text = "Line 4."
                      , correct = True
                      , why = "`Trans` needs the first fact to end where the second begins. Line 2 ends in `4` and line 1 begins with `2 + 2`. The fact on line 4 happens to be true, and that does not help."
                      }
                    , { text = "None. Every fact in the list is true."
                      , correct = False
                      , why = "Every fact is true. The kernel never asks whether a line is true. It asks whether the rule fits."
                      }
                    ]
              }
            ]
    }


popAfterPush : String
popAfterPush =
    """
popAfterPush : a -> Stack a -> Proof
popAfterPush x s =
    claim
        (equal
            (s |> Stack.push x |> Stack.pop)
            (Just ( x, s ))
        )
        refl
"""


theoremType : Lesson
theoremType =
    { teaches = [ "LCF" ]
    , blocks =
        [ Para "You already know a trick for making bad values impossible: the opaque type."
        , Code """
module Email exposing (Email, fromString)


type Email
    = Email String


fromString : String -> Maybe Email
fromString raw =
    if String.contains "@" raw then
        Just (Email raw)

    else
        Nothing
"""
        , Para "The module exposes `Email` and keeps its constructor to itself. Outside it nobody can write `Email \"nonsense\"`. Every `Email` in the program came through `fromString`, so every one of them contains an `@`."
        , Para "The kernel does the same with facts. A proven fact is a value of type `Theorem`, and this is the one function that makes them:"
        , Quote "src/Prover/Spec.elm" """
step : Environment -> Rule -> List Theorem -> Maybe Theorem
"""
        , Para "Hand it your program (the `Environment`), a rule, and the theorems the rule builds on. You get `Just` a new theorem if the rule fits, and `Nothing` if it does not. `Theorem` is exposed without its constructor, so there is no other way to get one. A test in the repo fails if that ever changes."
        , Picture Figures.theoremRoom
        , Para "That is the whole defence. The search is ordinary Elm code outside that module. It can be as buggy as it likes: it cannot hold a `Theorem` that did not come out of `step`, because the Elm compiler will not let it."
        , Named "LCF" "This design is called **LCF style**, after the 1970s prover that introduced it (Logic for Computable Functions). You will meet the three letters again: the project uses them to describe itself."
        ]
    , check =
        Answer
            [ { ask = "A teammate changes the kernel's exposing list from `Theorem` to `Theorem(..)`. What did they just break?"
              , shows = Bare
              , options =
                    [ { text = "Nothing. It only makes pattern matching more convenient."
                      , correct = False
                      , why = "It also lets anyone construct one, and that is the problem."
                      }
                    , { text = "Any module can now build a `Theorem` directly, without a rule."
                      , correct = True
                      , why = "With the constructor out in the open, `step` is no longer the only way in."
                      }
                    , { text = "The search can no longer use theorems."
                      , correct = False
                      , why = "Exposing more never takes access away."
                      }
                    ]
              }
            , { ask = "A clever new proof search is added, and it has a bug. Which of these can happen? Tick every one."
              , shows = Bare
              , options =
                    [ { text = "It fails to find a proof that exists."
                      , correct = True
                      , why = "Annoying, and safe."
                      }
                    , { text = "It ends up holding a `Theorem` that the rules do not allow."
                      , correct = False
                      , why = "It would have to build one without `step`, and the compiler rules that out."
                      }
                    , { text = "It asks `step` for something no rule allows, and gets `Nothing`."
                      , correct = True
                      , why = "Then no theorem is made, and the claim stays unproved."
                      }
                    ]
              }
            ]
    }


certificate : Lesson
certificate =
    { teaches = [ "certificate", "fuel" ]
    , blocks =
        [ Para "The search does not write out the twelve tiny lines you read in _Inference rules_. It writes down something shorter, and that is unpacked into the twelve lines before the kernel sees anything. Run this and compare the two tables:"
        , Run
            (Kit.onStack "certificate-first" [ "claim", "equal", "refl" ]
                |> Kit.code popAfterPush
                |> Kit.expecting
                    [ Verifies "popAfterPush"
                    , Nodes "popAfterPush" 3
                    , KernelSteps "popAfterPush" 12
                    ]
                |> Kit.extra ShowCertificate
                |> Kit.extra ShowKernelSteps
            )
        , Para "The first table is the **certificate**: the goal, plus a short recipe for reaching it. Each line of the recipe is a _node_. This one has three:"
        , Points
            [ "Node 0, `Compute`: run the left side for 3 steps and the right side for 0, and they come out as the same expression."
            , "Nodes 1 and 2, `ForAllIntro`: so it holds for every `s`, and then for every `x`."
            ]
        , Para "Those step counts are called **fuel**. The search found them by trying. Whoever checks the certificate does no searching: it runs at most that many steps and looks. You have written fuel by hand before: `compute 3`."
        , Picture Figures.certificateUnpacked
        , Para "The second table is what the three nodes unpack into: the twelve rules for the kernel. Same proof, packed and unpacked. On the command line, `--spec` prints both counts. `Spec` is the kernel's module, so _spec steps_ are kernel rules:"
        , Transcript "elm-prove check examples/stack --spec" """
elm-prove check: PASS (5/5 verified, 5 Spec.Theorem) [exact (mathematical Int)]
  [OK]   StackProofs.roundTrip [theorem] (3 nodes, 12 spec steps)
  [OK]   StackProofs.peekPush [theorem] (3 nodes, 12 spec steps)
  [OK]   StackProofs.appendEmpty [theorem] (12 nodes, 29 spec steps)
  [OK]   StackProofs.appendAssoc [theorem] (14 nodes, 46 spec steps)
  [OK]   StackProofs.sizeAppend [theorem] (95 nodes, 133 spec steps)
"""
        , Para "`5 Spec.Theorem` counts the rows that printed their spec steps. It is not the number of rows the kernel went through: the kernel goes through every `[OK]` row, with `--spec` or without."
        ]
    , check =
        Answer
            [ { ask = "A node says: run `A` for 2 steps and `B` for 0, and they come out the same. When the certificate is checked, two steps of `A` do not give `B`. What happens?"
              , shows = Bare
              , options =
                    [ { text = "`A` is run a little longer, to see whether it gets there."
                      , correct = False
                      , why = "That would be searching. The check runs what the node says, and no more."
                      }
                    , { text = "The node is skipped."
                      , correct = False
                      , why = "Later nodes build on it, so nothing can be skipped."
                      }
                    , { text = "The certificate is refused, and the claim shows as not proved."
                      , correct = True
                      , why = "A node is a promise about what running the code gives. One broken promise ends the proof."
                      }
                    ]
              }
            , { ask = "The certificate for `popAfterPush` has 3 nodes and unpacks into 12 rules. Which of the two does the kernel work through?"
              , shows = Bare
              , options =
                    [ { text = "The 12 rules."
                      , correct = True
                      , why = "The kernel only knows its own rules. Nodes are shorthand that has to be unpacked first."
                      }
                    , { text = "The 3 nodes."
                      , correct = False
                      , why = "There is no kernel rule called `Compute`. It unpacks into `Refl`, `StepTotal`, `Sym` and `Trans`."
                      }
                    , { text = "Neither. A verified certificate is trusted as it is."
                      , correct = False
                      , why = "Nothing the search hands over is trusted as it is."
                      }
                    ]
              }
            ]
    }


assumptions : Lesson
assumptions =
    { teaches = [ "⊢", "turnstile" ]
    , blocks =
        [ Para "Some proofs have to suppose something. `queuedStarts` only makes its claim for operations that are queued, so its proof supposes `isQueued op == True`. You have called that a hypothesis. The kernel calls it an _assumption_. How does a kernel that only holds proven facts suppose anything?"
        , Run
            (Kit.onLedger "assumptions-first" [ "claim", "equal", "refl", "when" ]
                |> Kit.code """
queuedStarts : Operation -> Proof
queuedStarts op =
    when (op |> isQueued)
        (claim (equal (op |> safeStart) (op |> startOperation)) refl)
"""
                |> Kit.expecting
                    [ Verifies "queuedStarts"
                    , KernelSteps "queuedStarts" 39
                    ]
                |> Kit.extra ShowKernelSteps
            )
        , Para "The list is long, so it is folded down to the lines that matter. Watch the _assuming_ column."
        , Points
            [ "Line 0 is the rule `Assume`. It may write down any statement at all. The price is in the _assuming_ column: the fact is only held under that assumption."
            , "Every line that builds on line 0 inherits the assumption, all the way down to line 36. Lines 7 and 12 are leftovers: the search worked something out there and never used it."
            , "Line 34 is where the assumption does its work. The rule `Subst` swaps equals for equals. Line 33 says `True == isQueued op`, so a fact about `if True then ...` becomes the same fact about `if isQueued op then ...`."
            , "Line 37 is the rule `Discharge`: the assumption is paid off. It moves across, so _assuming A, B holds_ becomes `A => B`, with nothing assumed."
            ]
        , Named "⊢" "Logicians write a theorem as `assumptions ⊢ conclusion`. The `⊢` is called a turnstile. Read it as _from these, this follows_. Line 36 is `A ⊢ B`. Line 37 is `⊢ A => B`."
        , Picture Figures.assumptionCrosses
        , Para "So a `Theorem` is never just a fact. It is a fact together with everything it still leans on. The kernel says so where it defines the type:"
        , Quote "src/Prover/Spec.elm" """
{-| Opaque proven judgment: `assumptions ⊢ conclusion` under `program`.
Constructor is intentionally NOT exposed.
-}
type Theorem
"""
        , Para "_Judgment_ is the logician's word for that pair. `program` is your code: the `Environment` that `step` is handed."
        , Para "A proof is finished when its last theorem is the goal, with nothing left in front of the `⊢`."
        ]
    , check =
        Answer
            [ { ask = "Is this proof finished?"
              , shows = Printed """
goal:        (double x) == (x + x)
last line:   (x == 0) ⊢ (double x) == (x + x)
"""
              , options =
                    [ { text = "Yes. The conclusion is the goal."
                      , correct = False
                      , why = "Only for an `x` that is `0`. The goal says nothing about `x` being `0`."
                      }
                    , { text = "No. The conclusion is the goal, but it still assumes `x == 0`."
                      , correct = True
                      , why = "What has been shown is at most `x == 0 => double x == x + x`, which is a weaker claim."
                      }
                    , { text = "Yes, as long as `x == 0` can be true."
                      , correct = False
                      , why = "An assumption that can be true is still an assumption."
                      }
                    ]
              }
            , { ask = "A lazy proof uses `Assume` on the goal itself, and stops. What does the kernel hold now?"
              , shows = Bare
              , options =
                    [ { text = "`goal ⊢ goal`. True, useless, and not finished."
                      , correct = True
                      , why = "The goal is still in front of the `⊢`. Assuming something never proves it."
                      }
                    , { text = "`⊢ goal`. The proof is finished."
                      , correct = False
                      , why = "`Assume` never gives a fact for free. Whatever it writes down stays in the assumptions."
                      }
                    , { text = "Nothing. `Assume` refuses statements that are not proved yet."
                      , correct = False
                      , why = "It accepts any statement. That is safe, because the price is always written down."
                      }
                    ]
              }
            ]
    }


replay : Lesson
replay =
    { teaches = [ "replay" ]
    , blocks =
        [ Para "You have every piece now. Here are the checks a certificate has to pass, written as one function:"
        , Quote "src/Prover/Check.elm" """
accept : Environment -> Formula -> Certificate -> Bool
accept prog goal cert =
    if cert.goal /= goal then
        False

    else
        -- fallback-ok: Failed expansion denotes the empty trace, which derives nothing.
        Spec.derives prog goal (Maybe.withDefault [] (expandToSpec prog cert))
"""
        , Para "Four checks hide in those lines:"
        , Points
            [ "**1. Same goal.** The goal inside the certificate is the goal read from your source. That is the `if`."
            , "**2. It unpacks.** Every node turns into kernel rules: it points only at earlier facts, and its fuel is enough. That is `expandToSpec`."
            , "**3. Every rule fits.** The kernel takes the rules one at a time through `step`, and none comes back `Nothing`."
            , "**4. It ends at the goal.** The last theorem is the goal, with nothing assumed."
            ]
        , Picture Figures.fourChecks
        , Para "`Formula` is the type of a goal. The comment covers check 2: when a node does not unpack, `expandToSpec` gives `Nothing`, `withDefault` turns that into an empty list of rules, and no rules derive no goal. _Trace_ is its word for the list of rules, and `fallback-ok` marks a default that a test in the repo wants explained."
        , Para "Checks 3 and 4 are `Spec.derives`. Running a written-down proof through the kernel like this is called a **replay**. Now try to get a doctored certificate past the four checks. Press every button under the result:"
        , Run
            (Kit.onStack "replay-first" [ "claim", "equal", "refl" ]
                |> Kit.code popAfterPush
                |> Kit.expecting
                    [ Verifies "popAfterPush"
                    , CaughtAt Engine.SwapGoal 1
                    , CaughtAt Engine.StarveFuel 2
                    , CaughtAt Engine.MisuseRule 3
                    , CaughtAt Engine.DropLastNode 4
                    , CaughtAt Engine.AssumeTheGoal 4
                    ]
                |> Kit.extra Tamper
            )
        , Para "Every ✓ in this course, and every `[OK]` on the command line, went through these four checks first."
        , Para "The command line lets you take the two jobs apart. `elm-prove check --certificate=proofs.json` saves the certificates the search found, with a copy of the Elm files they are about. It writes the file only when every claim is proved. `elm-prove replay proofs.json` puts them through the four checks again, against that copy, and never searches. So a replay vouches for the code as it was saved. After a change, run `check` again."
        ]
    , check =
        Answer
            [ { ask = "Somebody takes the honest certificate of a different true claim and writes your goal into its goal field. Every node unpacks, and every rule fits. Which check refuses it?"
              , shows = Bare
              , options =
                    [ { text = "Check 1: the goal inside is not yours."
                      , correct = False
                      , why = "It is yours. The field was overwritten, and the field is all that check 1 compares."
                      }
                    , { text = "None. Every step is valid."
                      , correct = False
                      , why = "Valid steps prove what they prove, and here that is the other claim."
                      }
                    , { text = "Check 4: the last theorem is the other claim, not your goal."
                      , correct = True
                      , why = "Check 1 compares what the certificate says it proves. Check 4 compares what the kernel ended up holding."
                      }
                    ]
              }
            , { ask = "The search is thrown out and replaced by a program that guesses certificates. Which of the four checks has to change?"
              , shows = Bare
              , options =
                    [ { text = "None of them."
                      , correct = True
                      , why = "The checks never ask where a certificate came from. A lucky guess that passes is a proof."
                      }
                    , { text = "Check 2, because guessed nodes may not unpack."
                      , correct = False
                      , why = "Then check 2 refuses them, exactly as it is."
                      }
                    , { text = "All four. They were written for the old search."
                      , correct = False
                      , why = "They were written against the kernel's rules, and those did not change."
                      }
                    ]
              }
            ]
    }


selfCheck : Lesson
selfCheck =
    { teaches = [ "sound" ]
    , blocks =
        [ Para "This is how the project describes itself:"
        , Quote "package.json" """
"description": "Zero-syntax theorem prover for Elm with an LCF self-verified certificate checker",
"""
        , Para "_Zero-syntax_: a proof file is plain Elm. _LCF_: a `Theorem` only comes out of `step`. That leaves _self-verified_. The certificate checker is `accept`, from _Replaying a proof_. It is not the checker of _Finding vs checking_: that one is the kernel. `accept` turns the kernel's answer into a `Bool`, and a `True` that did not come from the kernel would be a forged proof. But `accept` is ordinary Elm, and proving things about ordinary Elm is what elm-prove does. So the project states a claim about it:"
        , Quote "proofs/CheckProof.elm" """
{-| Universal soundness. No restriction on the number or kind of nodes,
the referenced indices, the declared goal, or the program being checked.
-}
acceptSound : Environment -> Formula -> Certificate -> Proof
acceptSound prog goal cert =
    claim
        (implies (equal (Check.accept prog goal cert) True)
            (equal (Spec.derives prog goal (Maybe.withDefault [] (Check.expandToSpec prog cert))) True)
        )
"""
        , Para "Read it like any other claim. For every program, every goal and every certificate: **if** `accept` says `True`, **then** the kernel derives that goal from the unpacked rules. The right side is the last line of `accept` itself. So the claim says: `accept` has no other way to reach `True`."
        , Picture Figures.noOtherRoad
        , Named "sound" "A check that never says yes when it should say no is called **sound**. That is the _soundness_ in the comment. Here _should_ means the kernel's verdict. _Universal_ means nothing is held back: any nodes, whichever earlier lines they point at (the referenced indices), and any goal written inside the certificate (the declared goal)."
        , Para "The proof is left out above. It is checked when the project checks itself:"
        , Transcript "elm-prove self-check" """
elm-prove self-check: PASS (82/82 verified, 82 Spec.Theorem) [exact (mathematical Int)]
  ...
  [OK]   CheckProof.acceptSound [theorem] (136 nodes, 181 spec steps)
"""
        , Label "What that buys, exactly"
        , Points
            [ "The checking code in `Check.elm` is pinned. A test in the repo makes twelve small wrong edits to it, one at a time, and `self-check` has to fail on each."
            , "Nothing is said about the kernel's rules being right, because the kernel is what checked this proof. A wrong rule would go straight through."
            , "An ordinary run does not even settle for a yes from `accept`. It makes the same four checks and keeps the `Theorem` the kernel hands back."
            ]
        ]
    , check =
        Answer
            [ { ask = "What does `acceptSound` rule out?"
              , shows = Bare
              , options =
                    [ { text = "A mistake in one of the kernel's rules."
                      , correct = False
                      , why = "The kernel is what checked the proof of `acceptSound`. It cannot be its own witness."
                      }
                    , { text = "`accept` saying yes to a certificate that the kernel does not derive the goal from."
                      , correct = True
                      , why = "For every program, goal and certificate, a `True` from `accept` comes with the kernel's own yes."
                      }
                    , { text = "A claim that does not say what you meant."
                      , correct = False
                      , why = "No theorem about `accept` can know what you meant."
                      }
                    ]
              }
            , { ask = "For which certificates does `acceptSound` hold?"
              , shows = Bare
              , options =
                    [ { text = "For the certificates in the test suite."
                      , correct = False
                      , why = "That would be testing. This is a proof about every input."
                      }
                    , { text = "For certificates the search produced."
                      , correct = False
                      , why = "The claim does not mention the search. It also covers doctored and random ones."
                      }
                    , { text = "For every certificate, including ones that nobody has written yet."
                      , correct = True
                      , why = "`cert` is an argument of the proof, so the claim is about every one of them."
                      }
                    ]
              }
            ]
    }


pipeline : Lesson
pipeline =
    { teaches = []
    , blocks =
        [ Para "Time to follow one proof all the way through. Here it is, running:"
        , Run
            (Kit.onStack "pipeline-first" [ "claim", "equal", "refl" ]
                |> Kit.code """
peekAfterPush : a -> Stack a -> Proof
peekAfterPush x s =
    claim (equal (s |> Stack.push x |> Stack.peek) (Just x)) refl
"""
                |> Kit.expecting
                    [ Verifies "peekAfterPush"
                    , Nodes "peekAfterPush" 3
                    , KernelSteps "peekAfterPush" 12
                    ]
                |> Kit.extra ShowCertificate
                |> Kit.extra ShowKernelSteps
            )
        , Para "Between your file and that ✓, six things happen, in this order:"
        , Compare [ "Stage", "What happens", "Module in `src/Prover`" ]
            [ [ "1. Read", "Your Elm files are parsed. The Elm compiler is not involved.", "`Lower`" ]
            , [ "2. Translate", "Your functions are rewritten as data the prover can run one step at a time. Proofs are set aside. They are not part of the program.", "`Lower`, `Resolve`" ]
            , [ "3. State", "The claim, its arguments and its conditions become one goal. No proof step is looked at yet.", "`Goal`" ]
            , [ "4. Search", "`refl` and the other proof words are carried out, and what they find is written down as a certificate.", "`Elaborate`, `Search`" ]
            , [ "5. Unpack", "Each certificate node becomes kernel rules.", "`Check`" ]
            , [ "6. Replay", "The kernel takes every rule through `step`, then checks that the last theorem is the goal with nothing assumed.", "`Spec`" ]
            ]
        , Picture Figures.sixStages
        , Para "Stage 2 turns your functions into data, and stages 4 to 6 run that data. None of them asks the Elm compiler. The prover carries its own description of how Elm evaluates, written in Elm. This course calls that its _model of Elm_, and the kernel's rules rest on it."
        , Para "You can see the work of four of the six above. The goal under the name is what stage 3 made. The certificate is what stage 4 made. The kernel's lines are stages 5 and 6."
        , Para "Stages 1 to 3 settle _what_ is being proved. Stages 4 and 5 are helpers that can be wrong without harm. Stage 6 decides."
        ]
    , check =
        Answer
            [ { ask = "At which stage does your `refl` do its work?"
              , shows = Bare
              , options =
                    [ { text = "Stage 3. It is part of the goal."
                      , correct = False
                      , why = "The goal is made without looking at a single proof step."
                      }
                    , { text = "Stage 4. It is an instruction to the search, which answers with certificate nodes."
                      , correct = True
                      , why = "Here it became one `Compute` node, and that unpacked into kernel rules."
                      }
                    , { text = "Stage 6. `refl` is a kernel rule."
                      , correct = False
                      , why = "The kernel has a rule called `Refl`, and your `refl` is not it. Yours ran code for three steps. The kernel's only says `a == a`."
                      }
                    ]
              }
            , { ask = "You mistype a claim. It now states something you did not mean, and that something is true. Which stage objects?"
              , shows = Bare
              , options =
                    [ { text = "Stage 3."
                      , correct = False
                      , why = "It turns your sentence into a goal faithfully, typo and all."
                      }
                    , { text = "Stage 6."
                      , correct = False
                      , why = "The kernel checks that the goal follows. It cannot know what you had in mind."
                      }
                    , { text = "None. Every stage does its job on the sentence you wrote."
                      , correct = True
                      , why = "Reading the goal and asking whether it is what you meant is the one job no stage can do for you."
                      }
                    ]
              }
            ]
    }


trustedBase : Lesson
trustedBase =
    { teaches = []
    , blocks =
        [ Para "Put the branch together and ask the real question. When elm-prove prints `[OK]`, what exactly are you relying on?"
        , Label "You do not have to trust"
        , Points
            [ "The search. Whatever it finds is replayed."
            , "The certificate. It is checked four ways."
            , "The code that unpacks certificates. Whatever it produces is replayed by the kernel."
            ]
        , Label "You do have to trust"
        , Points
            [ "**The kernel.** Its rules, and the model of Elm they rest on: how code evaluates, how types and integers behave."
            , "**The reading of your code.** Stages 1 to 3. If a function is translated wrongly, the theorem is about some other function."
            , "**The plumbing.** The code that picks out your claims, asks the kernel and prints what it said. If it skipped a claim there would be no row for it, so look for your row."
            , "**The ground under it.** The Elm compiler and the JavaScript engine that run elm-prove."
            , "**Yourself.** That the goal says what you meant."
            ]
        , Picture Figures.whatOkStandsOn
        , Para "The kernel's part of that list is pinned down in the repo, by a test:"
        , Quote "tests/Architecture.elm" """
trusted : Dict String (List String)
trusted =
    Dict.fromList
        [ ( "Graph", [ "Dict", "Set" ] )
        , ( "Int64", [] )
        , ( "Numeric", [ "Prover.Int64" ] )
        , ( "Elm", [ "Dict", "Set", "Prover.Graph", "Prover.Int64", "Prover.Numeric" ] )
        , ( "Coverage", [ "Dict", "Set", "Prover.Elm" ] )
        , ( "Sites", [ "Dict", "Set", "Prover.Elm" ] )
        , ( "Typing", [ "Dict", "Set", "Prover.Elm", "Prover.Coverage" ] )
        , ( "Spec", [ "Array", "Dict", "Set", "Prover.Elm", "Prover.Typing", "Prover.Sites", "Prover.Numeric" ] )
        ]
"""
        , Para "Each line names a trusted module and the only modules it may import. `Spec` is the rules. `Elm` is how code runs, and which recursion ends. `Typing` is the types. `Numeric` and `Int64` are how integers behave. `Graph`, `Coverage` and `Sites` are small helpers: which functions call which, whether a `case` covers every constructor, and where a function is called."
        , Picture Figures.trustedModules
        , Para "The test fails if one of them imports anything else, outgrows its size limit, or lets the `Theorem` constructor out. No line mentions the search."
        , Para "It is not tiny: about two fifths of the prover's code. But it is a fixed list that you can read, and it does not grow when the search gets cleverer."
        ]
    , check =
        Answer
            [ { ask = "A claim about your code shows `[OK]`. Which of these could still leave you believing something false about your real program? Tick every one."
              , shows = Bare
              , options =
                    [ { text = "A bug in the search that finds proofs."
                      , correct = False
                      , why = "Whatever the search produces is replayed by the kernel."
                      }
                    , { text = "A mistake in one of the kernel's rules."
                      , correct = True
                      , why = "The kernel is trusted. Tests and people reading it are all that keep it right. It cannot be its own witness."
                      }
                    , { text = "A certificate that somebody doctored."
                      , correct = False
                      , why = "You tried. The four checks refuse it."
                      }
                    , { text = "Your function being translated wrongly when it is read in."
                      , correct = True
                      , why = "Then the theorem is real, and it is about a different function."
                      }
                    , { text = "The goal not saying what you meant."
                      , correct = True
                      , why = "The prover proves the sentence you wrote, not the one you had in mind."
                      }
                    ]
              }
            ]
    }
