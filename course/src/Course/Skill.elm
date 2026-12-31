module Course.Skill exposing
    ( Block(..)
    , Branch(..)
    , Check(..)
    , Exhibit(..)
    , Expectation(..)
    , Extra(..)
    , Lab
    , Lesson
    , Meta
    , Option
    , Pass(..)
    , Question
    , SkillId(..)
    , Step
    , labOf
    , questionsOf
    )

{-| The vocabulary every lesson is written in.

A `SkillId` is a custom type on purpose: a prerequisite that does not exist is
a compile error, not a broken link.

-}

import Course.Engine as Engine
import Course.Figure exposing (Figure)


type SkillId
    = TestVsProof
    | Claim
    | ForEvery
    | Condition
    | Connectives
    | SayIt
    | Evaluation
    | Refl
    | Unknowns
    | Stuck
    | Cases
    | Rewrite
    | Induction
    | Arithmetic
    | NotFalse
    | Hypotheses
    | Impossible
    | BothHalves
    | Auto
    | ProveIt
    | CommandLine
    | Termination
    | Structural
    | Measure
    | Contracts
    | Targets
    | FinePrint
    | FindVsCheck
    | Rules
    | TheoremType
    | Assumptions
    | Certificate
    | Replay
    | Pipeline
    | SelfCheck
    | TrustedBase
    | Understand


type Branch
    = Stating
    | Proving
    | Bounding
    | Trusting
    | Summit


{-| Where a skill sits in the tree. `at` is its column and its row, counted
from the ground up, so every prerequisite is drawn below the skill it supports.
-}
type alias Meta =
    { title : String
    , tag : Maybe String
    , promise : String
    , branch : Branch
    , needs : List SkillId
    , at : ( Float, Int )
    }


{-| What a skill teaches. `teaches` lists the words and symbols this lesson
introduces: the build refuses a lesson that uses one of them before a
prerequisite has taught it.
-}
type alias Lesson =
    { teaches : List String
    , blocks : List Block
    , check : Check
    }


{-| Prose is plain text with three marks: `code`, **strong** and _emphasis_.

`Quote file code` is code copied out of the repo, and `Transcript command
output` is what a command printed. The build checks both against the real
thing. `Picture` is a drawing: every lesson has at least one, and the words
in it are held to the same rules as the prose.

-}
type Block
    = Para String
    | Label String
    | Points (List String)
    | Code String
    | Plain String
    | Steps (List Step)
    | Named String String
    | Compare (List String) (List (List String))
    | Quote String String
    | Transcript String String
    | Picture Figure
    | Run Lab


type alias Step =
    { expression : String
    , because : String
    }


{-| How a skill is mastered: a live proof, some questions, or, for the main
skill, both.
-}
type Check
    = Solve Lab
    | Answer (List Question)
    | Both Lab (List Question)


{-| The questions a check asks, if it asks any.
-}
questionsOf : Check -> List Question
questionsOf check =
    case check of
        Solve _ ->
            []

        Answer questions ->
            questions

        Both _ questions ->
            questions


{-| The live proof a check asks for, if it asks for one.
-}
labOf : Check -> Maybe Lab
labOf check =
    case check of
        Solve lab ->
            Just lab

        Answer _ ->
            Nothing

        Both lab _ ->
            Just lab


type alias Question =
    { ask : String
    , shows : Exhibit
    , options : List Option
    }


{-| What a question puts on the table: nothing, Elm code, or something a tool
printed.
-}
type Exhibit
    = Bare
    | Source String
    | Printed String


type alias Option =
    { text : String
    , correct : Bool
    , why : String
    }


{-| One live prover session. `context` files are read-only, the learner edits
`body`, and `header ++ body` is what the prover receives at `path`.
-}
type alias Lab =
    { id : String
    , task : String
    , context : List Engine.File
    , path : String
    , header : String
    , body : String
    , solution : String
    , pass : Pass
    , expect : List Expectation
    , auto : Bool
    , extras : List Extra
    , hints : List String
    }


{-| When a task counts as done. Goals are compared with the goals of the
reference solution, so a correct proof of some other claim does not pass.

`ProveByHand names words` also refuses a proof that mentions one of the words,
and `ProveUsing names words` refuses one that leaves a word out: the task is
practice for exactly that move. `Repair` is for a claim that starts out false:
the goal to reach is not shown, because it would give the answer away.
`Terminates` wants the named functions off the list of functions not shown to
terminate. `Holds` wants every row of the named proofs verified, whatever
their goals turn out to be.

-}
type Pass
    = Explore
    | StateGoal (List String)
    | ProveGoal (List String)
    | ProveByHand (List String) (List String)
    | ProveUsing (List String) (List String)
    | Repair (List String)
    | Terminates (List String)
    | Holds (List String)


{-| What the lesson text promises about a lab's starting code. The build runs
the real prover and fails if any of these is not what actually happens.
`Without proof expectation` takes the named proof out of the starting code
first. `CaughtAt attack check` says which of the four checks rejects a
doctored certificate.
-}
type Expectation
    = Verifies String
    | Fails String String
    | GoalIs String String
    | Refuses String
    | VerifiesOn Engine.Target String
    | FailsOn Engine.Target String String
    | KernelSteps String Int
    | Nodes String Int
    | Unterminated (List String)
    | Without String Expectation
    | CaughtAt Engine.Attack Int


{-| What a lab shows besides the editor and the prover's answer.
`GoalOnRequest` folds the goal to reach away until the learner asks for it:
the task gives the claim in English, and turning English into a claim is the
skill being checked.
-}
type Extra
    = ShowCertificate
    | ShowKernelSteps
    | Tamper
    | PickTarget
    | ShowUnproven
    | GoalOnRequest
