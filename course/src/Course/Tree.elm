module Course.Tree exposing
    ( Status(..)
    , all
    , ancestors
    , branchName
    , fromSlug
    , meta
    , next
    , slug
    , status
    , unlocks
    )

{-| The skill tree itself: every skill, what it stands on, and where it is
drawn. Read `meta` top to bottom and you have the whole breakdown of the main
skill, from `Understand` down to the three skills that need nothing but Elm.
-}

import Course.Skill exposing (Branch(..), Meta, SkillId(..))
import Set exposing (Set)


all : List SkillId
all =
    [ TestVsProof
    , Claim
    , ForEvery
    , Condition
    , Connectives
    , SayIt
    , Evaluation
    , Refl
    , Unknowns
    , Stuck
    , Cases
    , Rewrite
    , Induction
    , Arithmetic
    , NotFalse
    , Hypotheses
    , Impossible
    , BothHalves
    , Auto
    , ProveIt
    , CommandLine
    , Termination
    , Structural
    , Measure
    , Contracts
    , Targets
    , FinePrint
    , FindVsCheck
    , Rules
    , TheoremType
    , Assumptions
    , Certificate
    , Replay
    , Pipeline
    , SelfCheck
    , TrustedBase
    , Understand
    ]


meta : SkillId -> Meta
meta id =
    case id of
        Understand ->
            { title = "Understand formal proofs in elm-prove"
            , tag = Nothing
            , promise = "Read, write, prove and trust claims about Elm code."
            , branch = Summit
            , needs = [ SayIt, ProveIt, FinePrint, TrustedBase ]
            , at = ( 3.5, 11 )
            }

        -- State it: say exactly what you mean
        SayIt ->
            { title = "State any claim"
            , tag = Nothing
            , promise = "Turn a sentence about your code into a claim the prover can check."
            , branch = Stating
            , needs = [ Connectives ]
            , at = ( 0, 10 )
            }

        Connectives ->
            { title = "Bigger statements"
            , tag = Just "and"
            , promise = "Build big statements out of small ones."
            , branch = Stating
            , needs = [ Condition ]
            , at = ( 0, 4 )
            }

        Condition ->
            { title = "Conditions"
            , tag = Just "when"
            , promise = "Limit a claim to the inputs it is meant for."
            , branch = Stating
            , needs = [ ForEvery ]
            , at = ( 0, 3 )
            }

        ForEvery ->
            { title = "For every input"
            , tag = Just "∀"
            , promise = "State a claim about every input at once."
            , branch = Stating
            , needs = [ Claim ]
            , at = ( 0, 2 )
            }

        Claim ->
            { title = "Writing a claim"
            , tag = Just "claim"
            , promise = "Write a claim in Elm and read what the prover says back."
            , branch = Stating
            , needs = [ TestVsProof ]
            , at = ( 0, 1 )
            }

        TestVsProof ->
            { title = "Tests vs proofs"
            , tag = Nothing
            , promise = "Say what a proof gives you that a test suite cannot."
            , branch = Stating
            , needs = []
            , at = ( 0, 0 )
            }

        -- Prove it: give a reason that covers every input
        ProveIt ->
            { title = "Prove a new claim"
            , tag = Nothing
            , promise = "Prove a claim nobody proved for you."
            , branch = Proving
            , needs = [ BothHalves, Auto ]
            , at = ( 2, 10 )
            }

        BothHalves ->
            { title = "Both halves"
            , tag = Just "split"
            , promise = "Prove two facts stated as one claim, each half with its own reason."
            , branch = Proving
            , needs = [ Connectives, Unknowns ]
            , at = ( 1, 8 )
            }

        Auto ->
            { title = "Letting it search"
            , tag = Just "auto"
            , promise = "Hand routine proofs to the search, and take over when it gives up."
            , branch = Proving
            , needs = [ Induction, Impossible, NotFalse ]
            , at = ( 2, 8 )
            }

        Induction ->
            { title = "Induction"
            , tag = Nothing
            , promise = "Prove claims about recursive data by leaning on the smaller case."
            , branch = Proving
            , needs = [ Rewrite ]
            , at = ( 1, 7 )
            }

        Rewrite ->
            { title = "Reusing a proof"
            , tag = Just "rewrite"
            , promise = "Use a claim you already proved as a step in another proof."
            , branch = Proving
            , needs = [ Cases ]
            , at = ( 1, 6 )
            }

        Cases ->
            { title = "Case analysis"
            , tag = Just "case"
            , promise = "Unstick a proof by covering every constructor."
            , branch = Proving
            , needs = [ Stuck ]
            , at = ( 1, 5 )
            }

        Impossible ->
            { title = "Impossible cases"
            , tag = Just "impossible"
            , promise = "Close a case by showing it can never happen."
            , branch = Proving
            , needs = [ Hypotheses, Cases ]
            , at = ( 2, 6 )
            }

        Hypotheses ->
            { title = "Using a hypothesis"
            , tag = Nothing
            , promise = "Use the condition of a claim as a fact inside its proof."
            , branch = Proving
            , needs = [ Stuck, Condition ]
            , at = ( 2, 5 )
            }

        NotFalse ->
            { title = "Unproved is not false"
            , tag = Nothing
            , promise = "Tell a false claim from one the prover merely failed to prove."
            , branch = Proving
            , needs = [ Arithmetic ]
            , at = ( 3, 6 )
            }

        Arithmetic ->
            { title = "Number facts"
            , tag = Just "omega"
            , promise = "Prove what follows from the laws of integers, not from running code."
            , branch = Proving
            , needs = [ Stuck ]
            , at = ( 3, 5 )
            }

        Stuck ->
            { title = "Getting stuck"
            , tag = Nothing
            , promise = "Predict when evaluation cannot finish, and read the failure."
            , branch = Proving
            , needs = [ Unknowns ]
            , at = ( 2, 4 )
            }

        Unknowns ->
            { title = "Running with unknowns"
            , tag = Nothing
            , promise = "Prove a claim for every input with one evaluation."
            , branch = Proving
            , needs = [ Refl, ForEvery ]
            , at = ( 2, 3 )
            }

        Refl ->
            { title = "Proof by running it"
            , tag = Just "refl"
            , promise = "Prove a claim about concrete values by evaluating both sides."
            , branch = Proving
            , needs = [ Evaluation, Claim ]
            , at = ( 2, 2 )
            }

        Evaluation ->
            { title = "Running code by hand"
            , tag = Nothing
            , promise = "Evaluate an expression step by step, the way the prover does."
            , branch = Proving
            , needs = []
            , at = ( 2, 0 )
            }

        -- Fine print: what else gets checked, and what a verdict covers
        FinePrint ->
            { title = "Know what PASS covers"
            , tag = Nothing
            , promise = "Read a PASS line and say what it does and does not promise."
            , branch = Bounding
            , needs = [ Measure, Contracts, Targets ]
            , at = ( 4, 10 )
            }

        Measure ->
            { title = "Measures"
            , tag = Just "terminatesBy"
            , promise = "Prove that any other recursion ends by naming what shrinks."
            , branch = Bounding
            , needs = [ Structural, Connectives ]
            , at = ( 4, 9 )
            }

        Structural ->
            { title = "Recursion that must stop"
            , tag = Nothing
            , promise = "Recognise the recursion elm-prove accepts without being told."
            , branch = Bounding
            , needs = [ Termination, Induction ]
            , at = ( 4, 8 )
            }

        Termination ->
            { title = "Why functions must end"
            , tag = Nothing
            , promise = "Explain why a prover cannot treat every call as a value."
            , branch = Bounding
            , needs = [ Arithmetic ]
            , at = ( 4, 6 )
            }

        Contracts ->
            { title = "Contracts"
            , tag = Just "requires"
            , promise = "Put a precondition on a function and have every call checked."
            , branch = Bounding
            , needs = [ Hypotheses ]
            , at = ( 5, 7 )
            }

        Targets ->
            { title = "Which integers?"
            , tag = Just "--target"
            , promise = "Say which numbers a proof was checked against, and why it matters."
            , branch = Bounding
            , needs = [ Arithmetic, CommandLine ]
            , at = ( 5, 6 )
            }

        CommandLine ->
            { title = "Running elm-prove"
            , tag = Just "check"
            , promise = "Run the prover in a terminal and read every row it prints."
            , branch = Bounding
            , needs = [ Refl ]
            , at = ( 5, 4 )
            }

        -- Trust it: why Verified can be believed
        TrustedBase ->
            { title = "Know what you trust"
            , tag = Nothing
            , promise = "List exactly what a Verified claim rests on."
            , branch = Trusting
            , needs = [ SelfCheck, Pipeline ]
            , at = ( 6, 10 )
            }

        SelfCheck ->
            { title = "What self-verified means"
            , tag = Just "acceptSound"
            , promise = "Read the theorem elm-prove proves about its own code, and say exactly what it buys."
            , branch = Trusting
            , needs = [ Replay, Connectives ]
            , at = ( 6, 8 )
            }

        Pipeline ->
            { title = "File to theorem"
            , tag = Nothing
            , promise = "Follow one proof from your Elm file to an accepted theorem."
            , branch = Trusting
            , needs = [ Replay ]
            , at = ( 7, 8 )
            }

        Replay ->
            { title = "Replaying a proof"
            , tag = Just "accept"
            , promise = "Name the four checks behind the word Verified."
            , branch = Trusting
            , needs = [ Assumptions, Certificate ]
            , at = ( 6, 7 )
            }

        Assumptions ->
            { title = "What a proof assumes"
            , tag = Just "⊢"
            , promise = "Say what a proof still assumes, and when it is finished."
            , branch = Trusting
            , needs = [ TheoremType, Hypotheses ]
            , at = ( 6, 6 )
            }

        Certificate ->
            { title = "Certificates"
            , tag = Nothing
            , promise = "Read the short recipe the search writes down, and see it unpacked for the kernel."
            , branch = Trusting
            , needs = [ Rules, CommandLine ]
            , at = ( 7, 5 )
            }

        TheoremType ->
            { title = "Theorems you can't forge"
            , tag = Just "Theorem"
            , promise = "Explain how Elm's type system stops anyone from faking a proof."
            , branch = Trusting
            , needs = [ Rules ]
            , at = ( 6, 5 )
            }

        Rules ->
            { title = "Inference rules"
            , tag = Nothing
            , promise = "Read a proof as a list of tiny steps, each allowed by a rule."
            , branch = Trusting
            , needs = [ FindVsCheck, Unknowns ]
            , at = ( 6, 4 )
            }

        FindVsCheck ->
            { title = "Finding vs checking"
            , tag = Nothing
            , promise = "Explain why the search can be clever and buggy while the part you trust stays put."
            , branch = Trusting
            , needs = []
            , at = ( 6, 0 )
            }


branchName : Branch -> String
branchName branch =
    case branch of
        Stating ->
            "State it"

        Proving ->
            "Prove it"

        Bounding ->
            "Fine print"

        Trusting ->
            "Trust it"

        Summit ->
            "The main skill"


{-| The name a skill has in the address bar.
-}
slug : SkillId -> String
slug id =
    (meta id).title
        |> String.toLower
        |> String.map
            (\char ->
                if Char.isAlphaNum char then
                    char

                else
                    '-'
            )
        |> String.split "-"
        |> List.filter (String.isEmpty >> not)
        |> String.join "-"


fromSlug : String -> Maybe SkillId
fromSlug wanted =
    all
        |> List.filter (\id -> slug id == wanted)
        |> List.head


{-| Everything a skill stands on, directly or through other skills.
-}
ancestors : SkillId -> List SkillId
ancestors id =
    let
        visit current seen =
            (meta current).needs
                |> List.foldl
                    (\need found ->
                        if List.member need found then
                            found

                        else
                            visit need (need :: found)
                    )
                    seen
    in
    visit id []


{-| The skills that list this one as a direct prerequisite.
-}
unlocks : SkillId -> List SkillId
unlocks id =
    all
        |> List.filter (\other -> List.member id (meta other).needs)


type Status
    = Mastered
    | Ready
    | Locked (List SkillId)


status : Set String -> SkillId -> Status
status mastered id =
    if Set.member (slug id) mastered then
        Mastered

    else
        case List.filter (\need -> not (Set.member (slug need) mastered)) (meta id).needs of
            [] ->
                Ready

            missing ->
                Locked missing


{-| The skill to do next: the lowest one that is ready, preferring skills
that unlock something on the way to the given goal.
-}
next : Set String -> Maybe SkillId
next mastered =
    all
        |> List.filter (\id -> status mastered id == Ready)
        |> List.sortBy (\id -> (meta id).at |> Tuple.second)
        |> List.head
