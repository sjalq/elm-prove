module OperationLedger exposing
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
