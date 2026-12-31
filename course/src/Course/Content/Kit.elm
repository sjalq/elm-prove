module Course.Content.Kit exposing
    ( byHand
    , code
    , editing
    , expecting
    , extra
    , hints
    , manual
    , mustHold
    , mustProve
    , mustProveUsing
    , mustRepair
    , mustState
    , mustTerminate
    , onLedger
    , onMerge
    , onStack
    , onlyProofs
    , solution
    , solveBySwapping
    , task
    , with
    )

{-| Small builders for live prover sessions, written to be piped:

    Kit.onStack "pop-after-push" [ "claim", "equal", "refl" ]
        |> Kit.code "..."
        |> Kit.expecting [ Verifies "popAfterPush" ]

-}

import Course.Engine as Engine
import Course.Skill exposing (Expectation, Extra, Lab, Pass(..))
import Course.Sources as Sources


{-| A session that proves things about `Stack`. The second argument lists the
names it imports from `Proof`.
-}
onStack : String -> List String -> Lab
onStack id words =
    session id words [ Sources.stack ] [ "import Stack exposing (Stack(..))" ]


onLedger : String -> List String -> Lab
onLedger id words =
    session id
        words
        [ Sources.ledger ]
        [ "import OperationLedger exposing (Event(..), Operation, Status(..), applyEvent, isQueued, isTerminal, safeStart, startOperation)" ]


onMerge : String -> List String -> Lab
onMerge id words =
    session id words [ Sources.mergeWithoutComments ] [ "import Merge" ]


onlyProofs : String -> List String -> Lab
onlyProofs id words =
    session id words [] []


{-| Add another read-only module and the line that imports it.
-}
with : Engine.File -> String -> List String -> Lab -> Lab
with file importLine words lab =
    { lab
        | context = lab.context ++ [ file ]
        , header = headerFor words (importLine :: importsOf lab)
    }


{-| A session where the learner edits code under test and the proofs are
read-only: the file at `path` starts with `header`, and `context` holds every
other file.
-}
editing : String -> String -> String -> List Engine.File -> Lab
editing id path header context =
    { id = id
    , task = ""
    , context = context
    , path = path
    , header = header
    , body = ""
    , solution = ""
    , pass = Explore
    , expect = []
    , auto = True
    , extras = []
    , hints = []
    }


session : String -> List String -> List Engine.File -> List String -> Lab
session id words context imports =
    { id = id
    , task = ""
    , context = context
    , path = "proofs/Lesson.elm"
    , header = headerFor words imports
    , body = ""
    , solution = ""
    , pass = Explore
    , expect = []
    , auto = True
    , extras = []
    , hints = []
    }


headerFor : List String -> List String -> String
headerFor words imports =
    let
        proofLine =
            "import Proof exposing (" ++ String.join ", " ("Proof" :: List.sort words) ++ ")"
    in
    "module Lesson exposing (..)\n\n"
        ++ String.join "\n" (List.sort (proofLine :: imports))
        ++ "\n\n\n"


importsOf : Lab -> List String
importsOf lab =
    lab.header
        |> String.lines
        |> List.filter (String.startsWith "import ")
        |> List.filter (String.startsWith "import Proof " >> not)


code : String -> Lab -> Lab
code body lab =
    { lab | body = tidy body }


solution : String -> Lab -> Lab
solution body lab =
    { lab | solution = tidy body }


{-| The solution is the starting code with a few pieces replaced.
-}
solveBySwapping : List ( String, String ) -> Lab -> Lab
solveBySwapping swaps lab =
    { lab | solution = List.foldl (\( from, to ) -> String.replace from to) lab.body swaps }


task : String -> Lab -> Lab
task words lab =
    { lab | task = words }


mustState : List String -> Lab -> Lab
mustState names lab =
    { lab | pass = StateGoal names }


mustProve : List String -> Lab -> Lab
mustProve names lab =
    { lab | pass = ProveGoal names }


{-| Proved, and with these words in the proof: the task is practice for them.
-}
mustProveUsing : List String -> List String -> Lab -> Lab
mustProveUsing names words lab =
    { lab | pass = ProveUsing names words }


{-| The claim starts out false and has to be put right. The goal to reach is
not shown to the learner, because it holds the answer.
-}
mustRepair : List String -> Lab -> Lab
mustRepair names lab =
    { lab | pass = Repair names }


mustTerminate : List String -> Lab -> Lab
mustTerminate functions lab =
    { lab | pass = Terminates functions }


mustHold : List String -> Lab -> Lab
mustHold names lab =
    { lab | pass = Holds names }


byHand : List String -> List String -> Lab -> Lab
byHand names forbidden lab =
    { lab | pass = ProveByHand names forbidden }


expecting : List Expectation -> Lab -> Lab
expecting expectations lab =
    { lab | expect = expectations }


{-| Do not run until the learner asks: for "predict first" moments.
-}
manual : Lab -> Lab
manual lab =
    { lab | auto = False }


extra : Extra -> Lab -> Lab
extra item lab =
    { lab | extras = lab.extras ++ [ item ] }


hints : List String -> Lab -> Lab
hints items lab =
    { lab | hints = items }


{-| Lesson code is written between triple quotes starting on its own line.
-}
tidy : String -> String
tidy body =
    String.trim body
