module Workshop.Lessons.Uploads exposing (lessons)

import Workshop.Content exposing (Lesson, question)


lessons : List Lesson
lessons =
    [ skill29, skill30, skill31, skill32, skill33, skill34, skill35, skill36, skill37, skill38, skill39 ]


skill29 : Lesson
skill29 =
    { number = 29
    , slug = "if"
    , group = "Handle late messages"
    , title = "Limit a rule to the right inputs"
    , heading = "How to define when Cancel works with an “if” rule"
    , needs = [ 6, 14 ]
    , situation = "Your editor uploads a document. The user clicks Cancel just as the upload finishes. You want Cancel to stop an upload that’s still running and leave an earlier success alone."
    , need = "You need to say when the rule applies. “If the upload is running, Cancel must stop it” gives you a starting condition and a required result."
    , walk = "Let’s follow a cancellation that arrives while the upload is running."
    , code = ""
    , explanation = "To break that rule you need an upload that starts in Running and ends somewhere other than Cancelled. If it was already Finished, this rule says nothing about it."
    , rule = "An **implication** says “if this condition holds, this result must follow”. The project writes it as `implies condition result`. Protecting an earlier success will need its own rule."
    , guide =
        question
            "The upload finished before you clicked Cancel. It stays finished. Did it break the rule?"
            ( "No, it was no longer running.", "We only made a promise for running uploads." )
            ( "Yes, every Cancel must change the status.", "Was the upload still running when Cancel arrived?" )
    , solo =
        question
            "“If the list is nonempty, its head exists.” Which result breaks that rule?"
            ( "`[ 7 ]` gives `Nothing`.", "Only the nonempty input meets the condition." )
            ( "`[]` gives `Nothing`.", "Start by checking when the promise applies." )
    , review =
        question
            "In “if an export is queued, Start runs it”, is a finished export covered?"
            ( "No.", "A finished export is outside the condition." )
            ( "Yes.", "A finished export is outside the condition." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "library/src/Proof.elm", "implies" )
    }


skill30 : Lesson
skill30 =
    { number = 30
    , slug = "job-status"
    , group = "Handle late messages"
    , title = "Identify the final states"
    , heading = "How to decide when to ignore a retry using the upload status"
    , needs = [ 29, 22 ]
    , situation = "A retry timer fires late. You want to start a waiting upload but leave a completed or cancelled upload alone."
    , need = "You need a way to recognise when the operation is over. A **terminal state** is a stopping point. This model has two."
    , walk = "Let’s use `Status` from the project’s `OperationLedger` to represent one upload. Which states should ignore a retry?"
    , code = """type Status
    = Queued
    | Running
    | Finished
    | Cancelled"""
    , explanation = "`isTerminal` returns `True` for both Finished and Cancelled. Either one means we should stop retrying. Only Finished means we should show “uploaded”."
    , rule = "`applyEvent event status` gives the next status after a message. A retry sends `Start`. Try it once from Queued and once from Finished."
    , guide =
        question
            "Which status should show an “uploaded” tick?"
            ( "Only Finished.", "Cancelled means the file wasn’t sent successfully." )
            ( "Either terminal status.", "Being over and succeeding are different." )
    , solo =
        question
            "Suppose the only requirement is “never go back to Running”. Would a switch from Finished to Cancelled break that exact rule?"
            ( "No. It is still over.", "Neither status is Running. Protecting the success tick needs a more precise rule." )
            ( "Yes, any status change breaks it.", "Which new status is forbidden?" )
    , review =
        question
            "Which input is still active?"
            ( "Running.", "A cancelled upload has stopped." )
            ( "Cancelled.", "A cancelled upload has stopped." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill31 : Lesson
skill31 =
    { number = 31
    , slug = "when"
    , group = "Handle late messages"
    , title = "Keep the starting condition"
    , heading = "How to rule out late retries with a conditional proof"
    , needs = [ 30 ]
    , situation = "You want to prove that no late message can restart an upload. Someone points out that Start should still work on a queued upload."
    , need = "You need to restrict the proof to uploads that have ended. The proof library’s `when` lets you make that condition explicit."
    , walk = "Read the last line first. If `st` is already terminal, the result of handling the message must be terminal too."
    , code = """staysDone : Status -> Event -> Proof
staysDone st event =
    claim
        (equal
            (st |> applyEvent event |> isTerminal)
            True
        )
        auto
        |> when (isTerminal st)"""
    , explanation = "The last line lets `auto` assume that the initial status is Finished or Cancelled. The claim must hold for every message in either state."
    , rule = "A **local assumption** is something you may use while proving a particular claim. The condition stays attached to the final result. It doesn’t change the running Elm code."
    , guide =
        question
            "A proof has the condition `when (isTerminal st)`. Does it cover Start sent to Queued?"
            ( "No. The condition is false.", "The event is arbitrary but the starting status is restricted." )
            ( "Yes. The event can be anything.", "Check the last line first." )
    , solo =
        question
            "You remove the condition and claim the result is always terminal. What input breaks that?"
            ( "Start sent to Queued.", "The queued upload can start running." )
            ( "Start sent to Finished.", "Find a status that can still start." )
    , review =
        question
            "Does `when` insert a runtime check?"
            ( "No.", "It limits the proof, leaving the Elm update code unchanged." )
            ( "Yes.", "It limits the proof, leaving the Elm update code unchanged." )
    , labs = [ 22 ]
    , challenge = Nothing
    , source = Just ( "examples/ledger/proofs/OperationLedgerProofs.elm", "terminalStaysTerminal" )
    }


skill32 : Lesson
skill32 =
    { number = 32
    , slug = "empty-condition"
    , group = "Handle late messages"
    , title = "Check the rule covers something"
    , heading = "How to spot a useless proof by checking its conditions"
    , needs = [ 31 ]
    , situation = "Your build says a proof about retries passed. You want to know whether it covers even one upload your app could actually create."
    , need = "Check that the starting conditions can all be true together. One example is enough to show that the rule applies somewhere."
    , walk = "Here `op` is one upload with one status. Try to find an upload that passes this check."
    , code = """eligible op =
    isQueued op && isFinished op"""
    , explanation = "An upload can’t be Queued and Finished at the same time. Even the claim “every eligible upload has zero retries” would pass, because no upload qualifies."
    , rule = "An “if” rule with an impossible condition is automatically true. This is called **vacuous truth**. Before relying on the proof, find a real input its condition covers."
    , guide =
        question
            "An upload has one status. Which status satisfies `isQueued op && isFinished op`?"
            ( "None.", "Queued fails the second test." )
            ( "Queued.", "Can the single status field hold two constructors?" )
    , solo =
        question
            "The rule says “if retries are below 0 and above 3, show a warning”. What does a proof of it tell you about retry 4?"
            ( "Nothing. The condition can never hold.", "Four fails the first test, and no integer meets both." )
            ( "The warning appears.", "Try finding any valid starting number." )
    , review =
        question
            "How can you check that a condition covers at least one input?"
            ( "Give an example satisfying it.", "The example rules out an empty set." )
            ( "Repeat the same implication.", "The example rules out an empty set." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/ledger/src/OperationLedger.elm", "Status" )
    }


skill33 : Lesson
skill33 =
    { number = 33
    , slug = "guard"
    , group = "Handle late messages"
    , title = "Block duplicate starts"
    , heading = "How to block duplicate starts with a guard"
    , needs = [ 32 ]
    , situation = "A user double-clicks Upload. The first click makes the upload Running. You want the second click to leave it alone."
    , need = "The project’s `startOperation` sets the status to Running whenever you call it. A **guard** is a test you run before making that call."
    , walk = "Let’s allow the call only when `isQueued op` says the upload is waiting."
    , code = """safeStart op =
    if isQueued op then
        startOperation op

    else
        op"""
    , explanation = "On the first click, `isQueued` is true and we call `startOperation`. On the second click it’s false, so we return the existing operation untouched."
    , rule = "We know the upload is queued at that call site because the only path to the call passes through the guard. A different caller could still forget the check."
    , guide =
        question
            "In `if isQueued op then startOperation op else op`, what do we know when the call runs?"
            ( "The upload is queued.", "Only the True branch makes the call." )
            ( "The upload has already finished.", "Look at the condition on the branch." )
    , solo =
        question
            "A shortcut calls `startOperation op` unconditionally. Does the button’s check protect the shortcut?"
            ( "No, it has its own path.", "The shortcut never goes through the button’s check." )
            ( "Yes, they call the same function.", "Trace just the shortcut." )
    , review =
        question
            "What does `safeStart` do to a finished upload?"
            ( "Returns it unchanged.", "Finished fails the guard." )
            ( "Runs it again.", "Finished fails the guard." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill34 : Lesson
skill34 =
    { number = 34
    , slug = "requires"
    , group = "Handle late messages"
    , title = "Check every caller"
    , heading = "How to catch a missing guard by declaring a precondition"
    , needs = [ 33 ]
    , situation = "Your Upload button checks the status. Someone adds a keyboard shortcut and calls `startOperation` directly. You want the build to catch that mistake."
    , need = "A **precondition** is a fact that must hold before a call. The project’s `requires` tells the checker to look for that fact at calls it checks."
    , walk = "Let’s put the queued condition on `startOperation`, then remove the guard in the lab."
    , code = """startRequiresQueued : Operation -> Proof
startRequiresQueued op =
    requires (isQueued op) (startOperation op)"""
    , explanation = "The guarded call has a reason to believe `isQueued op`. A direct call on an arbitrary operation lacks that reason. The checker points to the new obligation."
    , rule = "`when` restricts the inputs a proof covers. `requires` makes each checked caller justify the condition. The Elm guard is still what protects the running app."
    , guide =
        question
            "`startOperation` requires `isQueued op`. Which caller can show that condition holds?"
            ( "One inside `if isQueued op then`.", "The first branch supplies exactly the required fact." )
            ( "One inside `if isFinished op then`.", "Which status is owed?" )
    , solo =
        question
            "You want a proof to consider only successful uploads without placing a new requirement on callers. Which tool fits?"
            ( "`when`", "The condition belongs to this proof alone." )
            ( "`requires`", "Do you want to restrict the proof or check callers?" )
    , review =
        question
            "What extra fact must a new caller establish here?"
            ( "The upload is queued.", "The first argument of requires states the duty." )
            ( "The upload has an ID.", "The first argument of requires states the duty." )
    , labs = [ 24 ]
    , challenge = Nothing
    , source = Just ( "examples/ledger/proofs/OperationLedgerProofs.elm", "startRequiresQueued" )
    }


skill35 : Lesson
skill35 =
    { number = 35
    , slug = "invariant"
    , group = "Handle late messages"
    , title = "Keep the success tick"
    , heading = "How to protect a success tick by checking the status"
    , needs = [ 31 ]
    , situation = "The upload succeeded. A delayed Cancel arrives. The user still needs to know the file was uploaded."
    , need = "A claim that the upload is over would allow the success tick to disappear. You need the status itself to stay Finished."
    , walk = "Let’s start from Finished and leave the incoming message open. The proof should work for any event."
    , code = """keepSuccess : Event -> Proof
keepSuccess event =
    claim
        (equal (Finished |> applyEvent event) Finished)
        refl"""
    , explanation = "The Finished branch of `applyEvent` returns Finished without looking at the message. That gives us the same starting status for the next message."
    , rule = "An **invariant** is a fact that’s true at the start and stays true after each step. Here we start at the moment the upload succeeds. From then on the status stays Finished."
    , guide =
        question
            "In `Finished |> applyEvent event`, what can vary if we want to prove the result is always `Finished`?"
            ( "The event.", "The starting status is written into the expression." )
            ( "The initial status.", "Read the argument before the equals sign." )
    , solo =
        question
            "What would let you repeat the same argument from Cancelled?"
            ( "Show that every event leaves Cancelled unchanged.", "You need to get the same condition back after the step." )
            ( "Show that Cancelled is terminal once.", "What does a second message require as a starting point?" )
    , review =
        question
            "Why is preserving Finished stronger than keeping the upload terminal?"
            ( "Terminal also permits Cancelled.", "Only one of those states records success." )
            ( "They mean the same thing.", "Only one of those states records success." )
    , labs = [ 25 ]
    , challenge = Nothing
    , source = Just ( "examples/ledger/src/OperationLedger.elm", "applyEvent" )
    }


skill36 : Lesson
skill36 =
    { number = 36
    , slug = "history"
    , group = "Handle late messages"
    , title = "Cover a queue of messages"
    , heading = "How to cover every queue of late messages by induction"
    , needs = [ 35, 27 ]
    , situation = "An upload finishes while several messages are waiting. The success tick needs to survive the entire queue, whatever order the messages arrive in."
    , need = "You already know one message preserves Finished. Use induction on the list to turn that into a guarantee for any finite queue."
    , walk = "Let’s trace `run` with an empty queue, then with a Cancel followed by a Start."
    , code = """run events st =
    case events of
        [] ->
            st

        event :: rest ->
            st
                |> applyEvent event
                |> run rest"""
    , explanation = "An empty list returns Finished. Cancel leaves Finished alone, so the shorter list starts in Finished too. The same argument applies to Start and to each remaining message."
    , rule = "To cover any terminal start while keeping its **exact** status, you also need the one-message fact for Cancelled. The two starting states require the same reasoning."
    , guide =
        question
            "`run events st` handles the first message, then calls `run rest` with the updated status. Which argument gets smaller?"
            ( "The message list.", "The status is preserved as the list shrinks." )
            ( "The status.", "What is `rest`?" )
    , solo =
        question
            "Which fact is needed before applying the shorter-list result after the first event?"
            ( "The event kept the starting status unchanged.", "We can reuse the smaller proof because it starts in the protected state again." )
            ( "The remaining list is empty.", "Check the input passed to the recursive call." )
    , review =
        question
            "What is the base case for a history of messages?"
            ( "No events.", "The empty list returns the starting status." )
            ( "One successful event.", "The empty list returns the starting status." )
    , labs = []
    , challenge = Nothing
    , source = Nothing
    }


skill37 : Lesson
skill37 =
    { number = 37
    , slug = "eventually"
    , group = "Handle late messages"
    , title = "Check whether an upload finishes"
    , heading = "How to spot a stuck upload by looking for a repeating state"
    , needs = [ 36 ]
    , situation = "Support reports a spinner that never disappears. Your proof says completed uploads stay complete. Does that help a user whose upload is still running?"
    , need = "To guarantee an eventual finish you need a reason the status must change. A sequence that can repeat forever exposes what’s missing."
    , walk = "Let’s send a retry, `Start`, to a Running upload. Then send another."
    , code = "Running |> applyEvent Start"
    , explanation = "Each retry leaves Running unchanged. If the app only receives retries, the spinner can stay up forever. Your proof about Finished never gets a chance to apply."
    , rule = "A **safety** claim rules out a bad event, such as restarting after success. A **liveness** claim says something eventually happens. For that you might need a guarantee that a reply arrives and the app processes it."
    , guide =
        question
            "Which statement did the one-message proof establish?"
            ( "Finished cannot restart.", "It only tells us what happens after success." )
            ( "Every upload finishes.", "What status did it start in?" )
    , solo =
        question
            "You want the spinner eventually to disappear. Which new fact helps?"
            ( "Every request gets a final response that the app processes.", "A final response gives the app a reason to stop the spinner." )
            ( "A completed upload ignores retries.", "Imagine never getting a response." )
    , review =
        question
            "Is “a cancelled upload never restarts” a safety or liveness claim?"
            ( "Safety.", "A restart would be a specific forbidden event." )
            ( "Liveness.", "A restart would be a specific forbidden event." )
    , labs = [ 26 ]
    , challenge = Just 26
    , source = Just ( "examples/ledger/src/OperationLedger.elm", "applyEvent" )
    }


skill38 : Lesson
skill38 =
    { number = 38
    , slug = "read-proof"
    , group = "Handle late messages"
    , title = "Review a proof against the UI"
    , heading = "How to review a proof by trying a wrong result"
    , needs = [ 31, 35 ]
    , situation = "You’re reviewing a change to the upload screen. The author says this proof protects the success tick after any late message."
    , need = "You need to check whether a wrong status could still satisfy the equality. If it could, the proof leaves a gap in the user’s requirement."
    , walk = "Let’s try Finished as the starting status and Cancelled as a possible wrong answer."
    , code = """staysDone : Status -> Event -> Proof
staysDone st event =
    claim
        (equal
            (st |> applyEvent event |> isTerminal)
            True
        )
        auto
        |> when (isTerminal st)"""
    , explanation = "`isTerminal Finished` and `isTerminal Cancelled` both give `True`. The tick could disappear and this claim would still hold. The actual code keeps Finished, but this proof only establishes that the upload stays over."
    , rule = "In a review, name the starting condition, the inputs and the result the user needs. Here the result to compare with is `Finished` itself."
    , guide =
        question
            "The proof says a terminal upload stays terminal after a message. Which change could it miss?"
            ( "Changing Finished to Cancelled.", "Both of the first two states are terminal." )
            ( "Changing Finished to Running.", "What Boolean does isTerminal return in each case?" )
    , solo =
        question
            "The requirement is “never return to Running after cancellation”. Is staying terminal enough for that particular requirement?"
            ( "Yes. Neither terminal state is Running.", "The correct level of precision depends on the requirement." )
            ( "No, the exact status must always be tested.", "Which status would violate this narrower rule?" )
    , review =
        question
            "Can a precisely checked proof leave a product bug open?"
            ( "Yes, if the claim is too weak.", "The checker only establishes what was written." )
            ( "No.", "The checker only establishes what was written." )
    , labs = []
    , challenge = Nothing
    , source = Just ( "examples/ledger/proofs/OperationLedgerProofs.elm", "terminalStaysTerminal" )
    }


skill39 : Lesson
skill39 =
    { number = 39
    , slug = "your-proof"
    , group = "Handle late messages"
    , title = "Protect a cancellation"
    , heading = "How to protect a cancellation by checking the next status"
    , needs = [ 34, 37, 38 ]
    , situation = "A user cancels an upload. A delayed Start or Complete message is still in the queue. You want to keep showing Cancelled."
    , need = "You need the same exact-status check you used for a successful upload. This time the starting status and the required result are both Cancelled."
    , walk = "Let’s prove it for one arbitrary event, then work out how far that guarantee reaches."
    , code = """keepCancelled : Event -> Proof
keepCancelled event =
    claim
        (equal (Cancelled |> applyEvent event) Cancelled)
        refl"""
    , explanation = "The Cancelled branch ignores the event. You can repeat this one-step proof for any list of delayed messages. A shortcut that calls `startOperation` directly needs a separate guard, since it bypasses `applyEvent`."
    , rule = "This proof covers the status in the Elm model. Whether a remote service received bytes before cancellation needs separate evidence. Keep that distinction in your review."
    , guide =
        question
            "We proved that `Cancelled |> applyEvent event` stays `Cancelled`. Which retry goes through the function we checked?"
            ( "`Cancelled |> applyEvent Start`", "The claim names applyEvent." )
            ( "A direct call to `startOperation op`.", "Look for the function called inside the equality." )
    , solo =
        question
            "A reviewer says “the server can never receive a cancelled file”. What does our proof about `applyEvent` establish?"
            ( "The local status stays Cancelled after any event.", "No network action appears in this proof." )
            ( "The server received no data.", "Point to the expression that would represent a server response." )
    , review =
        question
            "Does a permanent Cancelled status guarantee an upload always finishes successfully?"
            ( "No.", "A protected cancellation makes no promise of success." )
            ( "Yes.", "A protected cancellation makes no promise of success." )
    , labs = [ 45 ]
    , challenge = Just 45
    , source = Just ( "examples/ledger/proofs/OperationLedgerProofs.elm", "cancelledStaysTerminal" )
    }
