module Course.Sources exposing (ledger, merge, mergeWithoutComments, stack)

{-| The code under test: verbatim copies of the example modules that ship with
elm-prove. The build fails if one of them drifts from the file in `examples/`.
-}

import Course.Engine as Engine


stack : Engine.File
stack =
    { path = "src/Stack.elm"
    , content = """module Stack exposing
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
            Push x (append rest b)


size : Stack a -> Int
size s =
    case s of
        Empty ->
            0

        Push _ rest ->
            1 + size rest
"""
    }


ledger : Engine.File
ledger =
    { path = "src/OperationLedger.elm"
    , content = """module OperationLedger exposing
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
    }


merge : Engine.File
merge =
    { path = "src/Merge.elm"
    , content = """module Merge exposing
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
    }


{-| `Merge.elm` as the lessons show it: the repo's file with its documentation
comments left out. Those comments name the measure the learner is asked to
find.
-}
mergeWithoutComments : Engine.File
mergeWithoutComments =
    { merge | content = withoutComments merge.content }


{-| Drop every documentation comment, and close the gap it leaves.
-}
withoutComments : String -> String
withoutComments source =
    source
        |> String.lines
        |> List.foldl
            (\line state ->
                if state.inside || String.startsWith "{-|" line then
                    { state | inside = not (String.endsWith "-}" line) }

                else if String.isEmpty line && state.blanks >= 2 then
                    state

                else
                    { state
                        | kept = line :: state.kept
                        , blanks =
                            if String.isEmpty line then
                                state.blanks + 1

                            else
                                0
                    }
            )
            { inside = False, kept = [], blanks = 0 }
        |> .kept
        |> List.reverse
        |> String.join "\n"
