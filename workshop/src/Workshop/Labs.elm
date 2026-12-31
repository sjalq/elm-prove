module Workshop.Labs exposing (all, broken, code, counter, get, header, licences, program, screen, weak, weakHeader)

import Dict exposing (Dict)
import Workshop.Content exposing (Lab)


get : Int -> Maybe Lab
get id =
    Dict.get id all


all : Dict Int Lab
all =
    Dict.fromList [ ( 4, lab4 ), ( 5, lab5 ), ( 9, lab9 ), ( 12, lab12 ), ( 13, lab13 ), ( 14, lab14 ), ( 15, lab15 ), ( 16, lab16 ), ( 19, lab19 ), ( 20, lab20 ), ( 22, lab22 ), ( 24, lab24 ), ( 25, lab25 ), ( 26, lab26 ), ( 29, lab29 ), ( 31, lab31 ), ( 32, lab32 ), ( 42, lab42 ), ( 44, lab44 ), ( 45, lab45 ) ]


lab4 : Lab
lab4 =
    { id = 4
    , name = "The whole promise"
    , modules = [ "Stack" ]
    , code = """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        auto"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), pop, push)


"""
    , instructions = "Check the full result, then try requiring the older stack to be empty."
    , verified = "Both the draft and the original stack come back."
    , variant =
        Just
            { label = "Empty remainder"
            , code = """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, Empty ))
        )
        auto"""
            , response = "After taking Draft off the stack, Idea should still be there. The proposed empty history is wrong."
            }
    , challenge = Nothing
    }


lab5 : Lab
lab5 =
    { id = 5
    , name = "Counterexamples"
    , modules = [ "Stack" ]
    , code = """emptyAfter : a -> Stack a -> Proof
emptyAfter x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, Empty ))
        )
        auto"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), pop, push)


"""
    , instructions = "Try proving that Undo erases the rest. Then fix the expectation using the initial history."
    , verified = "The result preserves the old history."
    , variant =
        Just
            { label = "Keep the old stack"
            , code = """emptyAfter : a -> Stack a -> Proof
emptyAfter x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        auto"""
            , response = "The expected pair now keeps the original history, even if it contains A."
            }
    , challenge = Nothing
    }


lab9 : Lab
lab9 =
    { id = 9
    , name = "Reflexivity"
    , modules = []
    , code = """same : Int -> Proof
same x =
    claim (equal x x) refl"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)


"""
    , instructions = "Try the same input on both sides, then replace the right side with 7."
    , verified = "Both occurrences of x name the same input."
    , variant =
        Just
            { label = "Compare with 7"
            , code = """same : Int -> Proof
same x =
    claim (equal x 7) refl"""
            , response = "Pick x equal to 3. The new goal would say 3 equals 7."
            }
    , challenge = Nothing
    }


lab12 : Lab
lab12 =
    { id = 12
    , name = "Reduction"
    , modules = [ "Stack" ]
    , code = """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        refl"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack, pop, push)


"""
    , instructions = "Run the Undo proof. Then try allowing no calculation steps with `compute 0`."
    , verified = "The check works without choosing a draft or a particular history."
    , variant =
        Just
            { label = "No reduction steps"
            , code = """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        (compute 0)"""
            , response = "With zero steps, the calls stay unopened. The same claim works with `refl`."
            }
    , challenge =
        Just
            { label = "Check the Undo preview"
            , instructions = "The editor reads the next draft with peek. Supply the final step that works once both sides reduce to the same expression."
            , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack, peek, push)


"""
            , code = """top : a -> Stack a -> Proof
top x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        §"""
            , solution = "refl"
            , help = "Use the rule you just used for the full Undo result."
            , success = "The preview shows the title you just saved."
            }
    }


lab13 : Lab
lab13 =
    { id = 13
    , name = "Proof search"
    , modules = [ "Stack" ]
    , code = """top : a -> Stack a -> Proof
top x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        auto"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack, peek, push)


"""
    , instructions = "Can the automatic search prove the preview shows the newest draft? Try leaving the proof open with `todo` too."
    , verified = "The search found a checked reason for every draft."
    , variant =
        Just
            { label = "Show the goal"
            , code = """top : a -> Stack a -> Proof
top x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        todo"""
            , response = "The equality is unchanged. The instructions leave it open."
            }
    , challenge = Nothing
    }


lab14 : Lab
lab14 =
    { id = 14
    , name = "Using a theorem"
    , modules = [ "Stack" ]
    , code = """top : a -> Stack a -> Proof
top x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        refl


seven : Stack Int -> Proof
seven s =
    top 7 s
        |> use
        |> claim (equal (s |> push 7 |> peek) (Just 7))"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack, peek, push)


"""
    , instructions = "Check the proof about revision seven, then cite the result for three instead."
    , verified = "The earlier equality matches the whole goal for revision seven."
    , variant =
        Just
            { label = "Cite revision 3"
            , code = """top : a -> Stack a -> Proof
top x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        refl


seven : Stack Int -> Proof
seven s =
    top 3 s
        |> use
        |> claim (equal (s |> push 7 |> peek) (Just 7))"""
            , response = "A fact about revision three does not establish this claim about revision seven."
            }
    , challenge = Nothing
    }


lab15 : Lab
lab15 =
    { id = 15
    , name = "Replacing equals"
    , modules = [ "Stack" ]
    , code = """top : a -> Stack a -> Proof
top x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        refl


pairTop : a -> Stack a -> Proof
pairTop x s =
    claim
        (equal
            ( s |> push x |> peek, s )
            ( Just x, s )
        )
        (refl |> rewrite (top x s))"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack, peek, push)


"""
    , instructions = "Replace just the preview in the first slot. Check that the original history remains in the second."
    , verified = "The two pairs match after the replacement."
    , variant = Nothing
    , challenge = Nothing
    }


lab16 : Lab
lab16 =
    { id = 16
    , name = "Proof by cases"
    , modules = [ "Light" ]
    , code = """twice : Switch -> Proof
twice s =
    case s of
        Off ->
            claim
                (equal (Off |> toggle |> toggle) Off)
                refl

        On ->
            claim
                (equal (On |> toggle |> toggle) On)
                refl"""
    , header = """module Lesson exposing (..)

import Light exposing (Switch(..), toggle)
import Proof exposing (..)


"""
    , instructions = "Run both starting cases. Then leave out the On branch."
    , verified = "Two clicks restore either starting state."
    , variant =
        Just
            { label = "Leave out On"
            , code = """twice : Switch -> Proof
twice s =
    case s of
        Off ->
            claim
                (equal (Off |> toggle |> toggle) Off)
                refl"""
            , response = "The proof leaves out the switch that started On."
            }
    , challenge = Nothing
    }


lab19 : Lab
lab19 =
    { id = 19
    , name = "Induction"
    , modules = [ "Stack" ]
    , code = """appendEmpty : Stack a -> Proof
appendEmpty s =
    case s of
        Empty ->
            claim (equal (append Empty Empty) Empty) refl

        Push x rest ->
            claim
                (equal
                    (append (Push x rest) Empty)
                    (Push x rest)
                )
                (refl |> rewrite (appendEmpty rest))"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), append)


"""
    , instructions = "Compare the handwritten cases with the short version using `induct s`."
    , verified = "The empty case and the step for one more draft cover every finite stack."
    , variant =
        Just
            { label = "Short proof"
            , code = """appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (append s Empty) s) (induct s)"""
            , response = "The tactic supplied the base case and the step."
            }
    , challenge =
        Just
            { label = "Group three imports"
            , instructions = "Joining three histories should keep the same order whichever pair you join first. Fill in `(induct name)` with the history the outer calls inspect."
            , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), append)


"""
            , code = """grouping : Stack a -> Stack a -> Stack a -> Proof
grouping a b c =
    claim
        (equal
            (append (append a b) c)
            (append b c |> append a)
        )
        §"""
            , solution = "(induct a)"
            , help = "The first history supplies the newest draft on both sides."
            , success = "The first stack gets smaller on each call. Your induction covers every history."
            }
    }


lab20 : Lab
lab20 =
    { id = 20
    , name = "Reusing a lemma"
    , modules = [ "Stack" ]
    , code = """appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (append s Empty) s) (induct s)


sameTop : Stack a -> Proof
sameTop s =
    claim
        (equal (append s Empty |> peek) (peek s))
        (refl |> rewrite (appendEmpty s))"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), append, peek)


"""
    , instructions = "Keep the claim. Remove the fact about loading an empty file and see where the proof stops."
    , verified = "Both previews receive the same stack."
    , variant =
        Just
            { label = "Skip the lemma"
            , code = """appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (append s Empty) s) (induct s)


sameTop : Stack a -> Proof
sameTop s =
    claim
        (equal (append s Empty |> peek) (peek s))
        refl"""
            , response = "With an unknown history, append cannot choose a branch. The earlier proof supplies the missing equality."
            }
    , challenge =
        Just
            { label = "Keep Undo working after an empty import"
            , instructions = "You showed that the preview survived. Now do the same for pop, using the proof that importing nothing leaves the history unchanged."
            , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), append, pop)


"""
            , code = """appendEmpty : Stack a -> Proof
appendEmpty s =
    claim (equal (append s Empty) s) (induct s)


samePop : Stack a -> Proof
samePop s =
    claim
        (equal (append s Empty |> pop) (pop s))
        §"""
            , solution = "(refl |> rewrite (appendEmpty s))"
            , help = "Build a plan with refl as the finish and rewrite with `appendEmpty s` before it. Put the whole plan in parentheses."
            , success = "Replacing the equal histories leaves the same preview on both sides."
            }
    }


lab22 : Lab
lab22 =
    { id = 22
    , name = "Local assumptions"
    , modules = [ "OperationLedger" ]
    , code = """staysTerminal : Status -> Event -> Proof
staysTerminal st event =
    claim
        (equal
            (st |> applyEvent event |> isTerminal)
            True
        )
        auto
        |> when (isTerminal st)"""
    , header = """module Lesson exposing (..)

import OperationLedger exposing (Event, Status, applyEvent, isTerminal)
import Proof exposing (..)


"""
    , instructions = "Remove the condition. Try Start on a queued upload."
    , verified = "Every message leaves a terminal upload in a terminal state."
    , variant =
        Just
            { label = "No assumption"
            , code = """staysTerminal : Status -> Event -> Proof
staysTerminal st event =
    claim
        (equal
            (st |> applyEvent event |> isTerminal)
            True
        )
        auto"""
            , response = "Start can turn Queued into Running. The condition excluded this input."
            }
    , challenge = Nothing
    }


lab24 : Lab
lab24 =
    { id = 24
    , name = "Caller contracts"
    , modules = [ "OperationLedger" ]
    , code = """startRequiresQueued : Operation -> Proof
startRequiresQueued op =
    requires (isQueued op) (startOperation op)"""
    , header = """module Lesson exposing (..)

import OperationLedger exposing (Operation, isQueued, startOperation)
import Proof exposing (..)


"""
    , instructions = "Compare the guarded button and the unchecked shortcut. The requirement stays the same."
    , verified = "Only a queued upload reaches the call."
    , variant =
        Just
            { label = "Bypass the guard"
            , code = """startRequiresQueued : Operation -> Proof
startRequiresQueued op =
    requires (isQueued op) (startOperation op)"""
            , response = "A finished upload can reach the shortcut. The caller has no check."
            }
    , challenge = Nothing
    }


lab25 : Lab
lab25 =
    { id = 25
    , name = "An invariant"
    , modules = [ "OperationLedger" ]
    , code = """finishedStaysTerminal : Event -> Proof
finishedStaysTerminal ev =
    claim (equal (Finished |> applyEvent ev) Finished) refl"""
    , header = """module Lesson exposing (..)

import OperationLedger exposing (Event, Status(..), applyEvent)
import Proof exposing (..)


"""
    , instructions = "Keep the same event and compare two different starting states."
    , verified = "Any message sent to Finished leaves the upload Finished."
    , variant =
        Just
            { label = "Start in Queued"
            , code = """finishedStaysTerminal : Event -> Proof
finishedStaysTerminal ev =
    claim (equal (Queued |> applyEvent ev) Finished) refl"""
            , response = "Start sent to Queued can produce Running."
            }
    , challenge = Nothing
    }


lab26 : Lab
lab26 =
    { id = 26
    , name = "All event histories"
    , modules = [ "OperationLedger", "Timeline" ]
    , code = """oneEvent : Event -> Status -> Proof
oneEvent event st =
    claim (equal (st |> applyEvent event) st) auto
        |> when (isTerminal st)"""
    , header = """module Lesson exposing (..)

import OperationLedger exposing (Event, Status, applyEvent, isTerminal)
import Proof exposing (..)


"""
    , instructions = "Check one event first. The exercise uses a list of them."
    , verified = "A terminal upload keeps its exact status through one message."
    , variant =
        Just
            { label = "Any starting state"
            , code = """oneEvent : Event -> Status -> Proof
oneEvent event st =
    claim (equal (st |> applyEvent event) st) auto"""
            , response = "Start moves a queued upload to Running. The original condition mattered."
            }
    , challenge =
        Just
            { label = "Protect the whole message queue"
            , instructions = "Use the same pattern as the stack proof. Which argument loses one item at every call? Supply `(induct name)`."
            , header = """module Lesson exposing (..)

import OperationLedger exposing (Event, Status, isTerminal)
import Proof exposing (..)
import Timeline exposing (run)


"""
            , code = """forever : List Event -> Status -> Proof
forever events st =
    claim
        (equal (run events st) st)
        §
        |> when (isTerminal st)"""
            , solution = "(induct events)"
            , help = "Look for the list that gets shorter."
            , success = "Each event keeps the exact status, so induction covers any finite queue."
            }
    }


lab29 : Lab
lab29 =
    { id = 29
    , name = "A decreasing sum"
    , modules = [ "Merge" ]
    , code = """weaveEnds : List Int -> List Int -> Proof
weaveEnds xs ys =
    terminatesBy (weave xs ys)
        (List.length xs + List.length ys)"""
    , header = """module Lesson exposing (..)

import Merge exposing (weave)
import Proof exposing (..)


"""
    , instructions = "Compare the total length with just the length of the first list."
    , verified = "The total number of items falls by one at every call."
    , variant =
        Just
            { label = "Only the first length"
            , code = """weaveEnds : List Int -> List Int -> Proof
weaveEnds xs ys =
    terminatesBy (weave xs ys)
        (List.length xs)"""
            , response = "The new left list can be longer than the original one. The sum still works."
            }
    , challenge =
        Just
            { label = "Find the decreasing argument"
            , instructions = "The countdown calls `countDown (n - 1) (acc + 1)` only while n is positive. Enter the argument that measures work left."
            , header = """module Lesson exposing (..)

import Merge exposing (countDown)
import Proof exposing (..)


"""
            , code = """countDownEnds : Int -> Int -> Proof
countDownEnds n acc =
    terminatesBy (countDown n acc) §"""
            , solution = "n"
            , help = "The accumulator grows on every call."
            , success = "The counter decreases with each call and stops when it reaches zero."
            }
    }


lab31 : Lab
lab31 =
    { id = 31
    , name = "Integer arithmetic"
    , modules = []
    , code = """balance : Int -> Proof
balance n =
    claim (equal (n + 2 - 2) n) omega"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)


"""
    , instructions = "Change the number added. See why the original sum still balances."
    , verified = "The net change is zero, for any mathematical integer."
    , variant =
        Just
            { label = "Add three"
            , code = """balance : Int -> Proof
balance n =
    claim (equal (n + 3 - 2) n) omega"""
            , response = "Starting with zero now gives one."
            }
    , challenge = Nothing
    }


lab32 : Lab
lab32 =
    { id = 32
    , name = "Runtime integers"
    , modules = []
    , code = """undo : Int -> Proof
undo n =
    claim (equal (n + 2 - 2) n) omega"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)


"""
    , instructions = "Check the same code with each target. Look at the intermediate addition."
    , verified = "Adding and subtracting two cancel under these rules."
    , variant = Nothing
    , challenge = Nothing
    }


lab42 : Lab
lab42 =
    { id = 42
    , name = "Replaying evidence"
    , modules = [ "Stack" ]
    , code = """onTop : a -> Stack a -> Proof
onTop x s =
    claim
        (equal (s |> push x |> peek) (Just x))
        refl"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack, peek, push)


"""
    , instructions = "Check the preview proof. Then replay it after changing the statement or the suggested method."
    , verified = "A three-instruction certificate expands into twelve checks for this original preview proof."
    , variant =
        Just
            { label = "Different goal"
            , code = """onTop : a -> Stack a -> Proof
onTop x s =
    claim
        (equal (s |> push x |> peek) (s |> push x |> peek))
        refl"""
            , response = "This new equality has a proof of its own. Try replaying the original now."
            }
    , challenge = Nothing
    }


lab44 : Lab
lab44 =
    { id = 44
    , name = "A stack theorem"
    , modules = [ "Stack" ]
    , code = """sizeAppend : Stack a -> Stack a -> Proof
sizeAppend a b =
    case a of
        Empty ->
            claim
                (equal
                    (Stack.append Empty b |> Stack.size)
                    (Stack.size Empty + Stack.size b)
                )
                omega

        Push x rest ->
            omega
                |> rewrite (sizeAppend rest b)
                |> claim
                    (equal
                        (Stack.append (Push x rest) b |> Stack.size)
                        (Stack.size (Push x rest) + Stack.size b)
                    )"""
    , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..))


"""
    , instructions = "Try leaving out the replacement. What can the arithmetic step still see?"
    , verified = "The count is correct for any two finite stacks under mathematical integer arithmetic."
    , variant =
        Just
            { label = "Arithmetic alone"
            , code = """sizeAppend : Stack a -> Stack a -> Proof
sizeAppend a b =
    case a of
        Empty ->
            claim
                (equal
                    (Stack.append Empty b |> Stack.size)
                    (Stack.size Empty + Stack.size b)
                )
                omega

        Push x rest ->
            omega
                |> claim
                    (equal
                        (Stack.append (Push x rest) b |> Stack.size)
                        (Stack.size (Push x rest) + Stack.size b)
                    )"""
            , response = "The arithmetic step still needs the relationship between the smaller counts."
            }
    , challenge =
        Just
            { label = "Finish the draft count"
            , instructions = "Supply the step that replaces the count of the joined smaller stack. The arithmetic finish is already there."
            , header = """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..))


"""
            , code = """sizeAppend : Stack a -> Stack a -> Proof
sizeAppend a b =
    case a of
        Empty ->
            claim
                (equal
                    (Stack.append Empty b |> Stack.size)
                    (Stack.size Empty + Stack.size b)
                )
                omega

        Push x rest ->
            omega
                |> §
                |> claim
                    (equal
                        (Stack.append (Push x rest) b |> Stack.size)
                        (Stack.size (Push x rest) + Stack.size b)
                    )"""
            , solution = "rewrite (sizeAppend rest b)"
            , help = "Use rewrite with the equality from `sizeAppend rest b`."
            , success = "The smaller result gives the counts that integer arithmetic needs."
            }
    }


lab45 : Lab
lab45 =
    { id = 45
    , name = "Protect cancelled uploads"
    , modules = [ "OperationLedger" ]
    , code = """keepCancelled : Event -> Proof
keepCancelled event =
    claim
        (equal (Cancelled |> applyEvent event) Cancelled)
        refl"""
    , header = """module Lesson exposing (..)

import OperationLedger exposing (Event(..), Status(..), applyEvent, isTerminal)
import Proof exposing (..)


"""
    , instructions = "Check that no message can restart a cancelled upload. Then try keeping a running upload unchanged instead."
    , verified = "The status remains Cancelled, even if Start arrives late."
    , variant =
        Just
            { label = "Try Running instead"
            , code = """keepRunning : Event -> Proof
keepRunning event =
    claim
        (equal (Running |> applyEvent event) Running)
        refl"""
            , response = "Complete can turn Running into Finished. A running upload does change."
            }
    , challenge =
        Just
            { label = "Preserve either terminal status"
            , instructions = "Now handle Finished and Cancelled together. The starting state is unknown. Choose a tactic that can search the different branches."
            , header = """module Lesson exposing (..)

import OperationLedger exposing (Event(..), Status(..), applyEvent, isTerminal)
import Proof exposing (..)


"""
            , code = """keepBoth : Status -> Event -> Proof
keepBoth st event =
    claim (equal (st |> applyEvent event) st) §
        |> when (isTerminal st)"""
            , solution = "auto"
            , help = "The automatic search can consider both constructors."
            , success = "Both final statuses stay exactly the same for every message."
            }
    }


code : String
code =
    """roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim
        (equal
            (s |> push x |> pop)
            (Just ( x, s ))
        )
        refl"""


weak : String
weak =
    """restoresTime : a -> Stack a -> Proof
restoresTime time earlier =
    claim
        (equal
            (earlier |> push time |> shown)
            (Just time)
        )
        refl"""


counter : String
counter =
    """lost : Proof
lost =
    claim
        (equal
            (Empty
                |> push "Idea"
                |> push "Draft"
                |> pop
            )
            (Just ( "Draft", Empty ))
        )
        refl"""


header : String
header =
    """module Lesson exposing (..)

import Proof exposing (..)
import Stack exposing (Stack(..), pop, push)


"""


weakHeader : String
weakHeader =
    """module Lesson exposing (..)

import Proof exposing (..)
import Screen exposing (shown)
import Stack exposing (Stack(..), pop, push)


"""


screen : String
screen =
    """module Screen exposing (shown)

import Stack exposing (Stack, pop)


shown : Stack a -> Maybe a
shown history =
    case pop history of
        Nothing ->
            Nothing

        Just ( time, _ ) ->
            Just time
"""


broken : String
broken =
    String.replace "Just ( x, rest )" "Just ( x, Empty )" (program "Stack")


program : String -> String
program name =
    case name of
        "Stack" ->
            """module Stack exposing
    ( Stack(..)
    , append
    , empty
    , peek
    , pop
    , push
    , size
    )


type Stack a
    = Empty
    | Push a (Stack a)


empty : Stack a
empty =
    Empty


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


peek : Stack a -> Maybe a
peek s =
    case s of
        Empty ->
            Nothing

        Push x _ ->
            Just x


append : Stack a -> Stack a -> Stack a
append a b =
    case a of
        Empty ->
            b

        Push x rest ->
            append rest b |> Push x


size : Stack a -> Int
size s =
    case s of
        Empty ->
            0

        Push _ rest ->
            1 + size rest
"""

        "Merge" ->
            """module Merge exposing
    ( countDown
    , weave
    )

{-| Non-structural recursive Elm functions certified via `Proof.terminatesBy`.
-}


{-| Alternating merge that swaps its two list arguments on every recursive call.
No single argument strictly decreases structurally, so `weave` requires the
sum measure `List.length xs + List.length ys`.
-}
weave : List Int -> List Int -> List Int
weave xs ys =
    case xs of
        [] ->
            ys

        x :: xt ->
            x :: weave ys xt


{-| Non-structural integer countdown recursion, certified by measure `n`.
-}
countDown : Int -> Int -> Int
countDown n acc =
    if n <= 0 then
        acc

    else
        countDown (n - 1) (acc + 1)
"""

        "OperationLedger" ->
            """module OperationLedger exposing
    ( Event(..)
    , Operation
    , Status(..)
    , applyEvent
    , isCancelled
    , isFinished
    , isQueued
    , isTerminal
    , safeStart
    , startOperation
    )

{-| MITI (Make Impossible Transitions Impossible) operation ledger state machine,
modeled after agent-harness's `OperationLedger`.
-}


type Status
    = Queued
    | Running
    | Finished
    | Cancelled


type Event
    = Start
    | Complete
    | Cancel
    | ClearHistory


type alias Operation =
    { id : String
    , status : Status
    , retries : Int
    }


isQueued : Operation -> Bool
isQueued op =
    case op.status of
        Queued ->
            True

        _ ->
            False


isFinished : Operation -> Bool
isFinished op =
    case op.status of
        Finished ->
            True

        _ ->
            False


isCancelled : Operation -> Bool
isCancelled op =
    case op.status of
        Cancelled ->
            True

        _ ->
            False


isTerminal : Status -> Bool
isTerminal st =
    case st of
        Finished ->
            True

        Cancelled ->
            True

        Queued ->
            False

        Running ->
            False


applyEvent : Event -> Status -> Status
applyEvent ev st =
    case st of
        Finished ->
            Finished

        Cancelled ->
            Cancelled

        Queued ->
            case ev of
                Start ->
                    Running

                Complete ->
                    Queued

                Cancel ->
                    Cancelled

                ClearHistory ->
                    Cancelled

        Running ->
            case ev of
                Start ->
                    Running

                Complete ->
                    Finished

                Cancel ->
                    Cancelled

                ClearHistory ->
                    Cancelled


{-| Precondition enforced by `OperationLedgerProofs.startRequiresQueued`:
may only be called when `isQueued op == True`.
-}
startOperation : Operation -> Operation
startOperation op =
    { op | status = Running }


safeStart : Operation -> Operation
safeStart op =
    if isQueued op then
        startOperation op

    else
        op
"""

        "Timeline" ->
            """module Timeline exposing (run)

import OperationLedger exposing (Event, Status, applyEvent)


run : List Event -> Status -> Status
run events st =
    case events of
        [] ->
            st

        event :: rest ->
            st
                |> applyEvent event
                |> run rest
"""

        "Light" ->
            """module Light exposing (Switch(..), toggle)


type Switch
    = Off
    | On


toggle : Switch -> Switch
toggle switch =
    case switch of
        Off ->
            On

        On ->
            Off
"""

        _ ->
            ""


licences : String
licences =
    """elm-prove
BSD 3-Clause License

Copyright (c) 2026, Schalk Dormehl

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.



elm/core 1.0.5
Copyright 2014-present Evan Czaplicki

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in the documentation and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its contributors may be used to endorse or promote products derived from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.


elm/json 1.1.3
Copyright (c) 2014-present, Evan Czaplicki

All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

    * Redistributions of source code must retain the above copyright
      notice, this list of conditions and the following disclaimer.

    * Redistributions in binary form must reproduce the above
      copyright notice, this list of conditions and the following
      disclaimer in the documentation and/or other materials provided
      with the distribution.

    * Neither the name of Evan Czaplicki nor the names of other
      contributors may be used to endorse or promote products derived
      from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.


stil4m/elm-syntax 7.3.9
The MIT License (MIT)

Copyright (c) 2018 Mats Stijlaart

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.



elm/parser 1.1.0
Copyright (c) 2017-present, Evan Czaplicki
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

* Redistributions of source code must retain the above copyright notice, this
  list of conditions and the following disclaimer.

* Redistributions in binary form must reproduce the above copyright notice,
  this list of conditions and the following disclaimer in the documentation
  and/or other materials provided with the distribution.

* Neither the name of the {organization} nor the names of its
  contributors may be used to endorse or promote products derived from
  this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.


rtfeldman/elm-hex 1.0.0
BSD 3-Clause License

Copyright (c) 2016, Richard Feldman
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

* Redistributions of source code must retain the above copyright notice, this
  list of conditions and the following disclaimer.

* Redistributions in binary form must reproduce the above copyright notice,
  this list of conditions and the following disclaimer in the documentation
  and/or other materials provided with the distribution.

* Neither the name of the copyright holder nor the names of its
  contributors may be used to endorse or promote products derived from
  this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.


stil4m/structured-writer 1.0.3
The MIT License (MIT)

Copyright (c) 2018 Mats Stijlaart

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""
