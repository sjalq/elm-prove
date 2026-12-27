module OperationLedgerProofs exposing
    ( cancelledStaysTerminal
    , clearHistoryAlwaysRetires
    , finishedStaysTerminal
    , startRequiresQueued
    , terminalStaysTerminal
    )

import OperationLedger exposing (Event(..), Operation, Status(..))
import Proof exposing (Proof, auto, claim, equal, refl, requires, when)


finishedStaysTerminal : Event -> Proof
finishedStaysTerminal ev =
    claim (equal (OperationLedger.applyEvent ev Finished) Finished) refl


cancelledStaysTerminal : Event -> Proof
cancelledStaysTerminal ev =
    claim (equal (OperationLedger.applyEvent ev Cancelled) Cancelled) refl


terminalStaysTerminal : Status -> Event -> Proof
terminalStaysTerminal st ev =
    when (OperationLedger.isTerminal st)
        (claim (equal (OperationLedger.isTerminal (OperationLedger.applyEvent ev st)) True) auto)


clearHistoryAlwaysRetires : Status -> Proof
clearHistoryAlwaysRetires st =
    claim (equal (OperationLedger.isTerminal (OperationLedger.applyEvent ClearHistory st)) True) auto


startRequiresQueued : Operation -> Proof
startRequiresQueued op =
    requires (OperationLedger.isQueued op) (OperationLedger.startOperation op)
