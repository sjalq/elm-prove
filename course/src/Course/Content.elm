module Course.Content exposing (figures, labs, lesson, mirrors)

{-| Which lesson belongs to which skill.
-}

import Course.Content.Bounding as Bounding
import Course.Content.Proving as Proving
import Course.Content.Stating as Stating
import Course.Content.Summit as Summit
import Course.Content.Trusting as Trusting
import Course.Figure exposing (Figure)
import Course.Skill exposing (Block(..), Check(..), Lab, Lesson, SkillId(..))


lesson : SkillId -> Lesson
lesson id =
    case id of
        TestVsProof ->
            Stating.testVsProof

        Claim ->
            Stating.claim

        ForEvery ->
            Stating.forEvery

        Condition ->
            Stating.condition

        Connectives ->
            Stating.connectives

        SayIt ->
            Stating.sayIt

        Evaluation ->
            Proving.evaluation

        Refl ->
            Proving.refl

        Unknowns ->
            Proving.unknowns

        Stuck ->
            Proving.stuck

        Cases ->
            Proving.cases

        Rewrite ->
            Proving.rewrite

        Induction ->
            Proving.induction

        Arithmetic ->
            Proving.arithmetic

        NotFalse ->
            Proving.notFalse

        Hypotheses ->
            Proving.hypotheses

        Impossible ->
            Proving.impossible

        BothHalves ->
            Proving.bothHalves

        Auto ->
            Proving.auto

        ProveIt ->
            Proving.proveIt

        CommandLine ->
            Bounding.commandLine

        Termination ->
            Bounding.termination

        Structural ->
            Bounding.structural

        Measure ->
            Bounding.measure

        Contracts ->
            Bounding.contracts

        Targets ->
            Bounding.targets

        FinePrint ->
            Bounding.finePrint

        FindVsCheck ->
            Trusting.findVsCheck

        Rules ->
            Trusting.rules

        TheoremType ->
            Trusting.theoremType

        Certificate ->
            Trusting.certificate

        Assumptions ->
            Trusting.assumptions

        Replay ->
            Trusting.replay

        SelfCheck ->
            Trusting.selfCheck

        Pipeline ->
            Trusting.pipeline

        TrustedBase ->
            Trusting.trustedBase

        Understand ->
            Summit.understand


{-| Lesson proofs that restate a proof shipped in the repo's examples. The
build checks that both state exactly the same goal.
-}
mirrors : List { lab : String, proof : String, repo : String }
mirrors =
    [ { lab = "for-every-first", proof = "popAfterPush", repo = "stack:roundTrip" }
    , { lab = "for-every-append", proof = "appendEmpty", repo = "stack:appendEmpty" }
    , { lab = "condition-first", proof = "terminalStays", repo = "ledger:terminalStaysTerminal" }
    , { lab = "say-it", proof = "cancelledStays", repo = "ledger:cancelledStaysTerminal" }
    , { lab = "say-it", proof = "clearHistoryRetires", repo = "ledger:clearHistoryAlwaysRetires" }
    , { lab = "unknowns-first", proof = "popAfterPush", repo = "stack:roundTrip" }
    , { lab = "unknowns-peek", proof = "peekAfterPush", repo = "stack:peekPush" }
    , { lab = "cases-ledger", proof = "clearHistoryRetires", repo = "ledger:clearHistoryAlwaysRetires" }
    , { lab = "induction-first", proof = "appendEmpty", repo = "stack:appendEmpty" }
    , { lab = "induction-assoc", proof = "appendAssoc", repo = "stack:appendAssoc" }
    , { lab = "impossible-first", proof = "terminalStays", repo = "ledger:terminalStaysTerminal" }
    , { lab = "auto-first", proof = "terminalStays", repo = "ledger:terminalStaysTerminal" }
    , { lab = "auto-size", proof = "sizeAppend", repo = "stack:sizeAppend" }
    , { lab = "structural-first", proof = "weaveEmptyLeft", repo = "merge:weaveEmptyLeft" }
    , { lab = "measure-first", proof = "countDownEnds", repo = "merge:countDownTerminates" }
    , { lab = "measure-weave", proof = "weaveEnds", repo = "merge:weaveTerminates" }
    , { lab = "contracts-first", proof = "startNeedsQueued", repo = "ledger:startRequiresQueued" }
    , { lab = "rules-first", proof = "popAfterPush", repo = "stack:roundTrip" }
    , { lab = "certificate-first", proof = "popAfterPush", repo = "stack:roundTrip" }
    , { lab = "replay-first", proof = "popAfterPush", repo = "stack:roundTrip" }
    , { lab = "pipeline-first", proof = "peekAfterPush", repo = "stack:peekPush" }
    ]


{-| The pictures a lesson shows, in the order it shows them.
-}
figures : SkillId -> List Figure
figures id =
    (lesson id).blocks
        |> List.filterMap
            (\block ->
                case block of
                    Picture figure ->
                        Just figure

                    _ ->
                        Nothing
            )


{-| Every live session of a lesson, the check last.
-}
labs : SkillId -> List Lab
labs id =
    let
        content =
            lesson id

        inBlocks =
            content.blocks
                |> List.filterMap
                    (\block ->
                        case block of
                            Run lab ->
                                Just lab

                            _ ->
                                Nothing
                    )
    in
    case content.check of
        Solve lab ->
            inBlocks ++ [ lab ]

        Answer _ ->
            inBlocks

        Both lab _ ->
            inBlocks ++ [ lab ]
