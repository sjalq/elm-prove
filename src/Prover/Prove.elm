module Prover.Prove exposing (parseAndLower, replayProject, replayProjectFor, verifyProject, verifyProjectFor, verifySelfCheck)

{-| Resolve the requested statements, admit measures, verify theorems in
source order, then check contracts. Replay follows the same plan as discovery.
-}

import Dict exposing (Dict)
import Elm.Syntax.Node as Node
import Prover.Build exposing (emptyCtx)
import Prover.Check exposing (Certificate)
import Prover.Elaborate exposing (buildTopTheorem)
import Prover.Elm as Elm
import Prover.Goal exposing (extractTopGoalWarm, setLocals)
import Prover.Lower exposing (RawProofDecl, SourceFile, lowerAllModules, lowerFor, parseAllFiles)
import Prover.Numeric as Num
import Prover.Obligations exposing (classify, invalidDeclarations, processMeasures, processRequires)
import Prover.Self as Self
import Prover.Spec as Spec
import Prover.Verification exposing (ClosedProof, Kind(..), Mode(..), ProofResult(..), VerifyReport, details, failResult, nameOf, qualified, verifyObligation)
import Set


{-| Parse, lower, and verify all proof declarations, `terminatesBy` measures,
and `requires` call-site contracts across a set of `.elm` source files.
-}
verifyProject : List SourceFile -> VerifyReport
verifyProject =
    verifyProjectFor Num.Exact


verifyProjectFor : Num.Target -> List SourceFile -> VerifyReport
verifyProjectFor target =
    runProject target Generate False


{-| Only source declarations define the statement and the set of obligations.
A replay never invokes proof search, even if a certificate is missing.
-}
replayProject : List SourceFile -> List { name : String, certificate : Certificate } -> VerifyReport
replayProject =
    replayProjectFor Num.Exact


replayProjectFor : Num.Target -> List SourceFile -> List { name : String, certificate : Certificate } -> VerifyReport
replayProjectFor target files entries =
    let
        index =
            Dict.fromList (List.map (\entry -> ( entry.name, entry.certificate )) entries)

        report =
            runProject target (Replay index) False files

        obligation row =
            case row of
                Registered _ _ ->
                    Nothing

                Verified _ ->
                    Just (qualified (nameOf row))

                Rejected _ _ _ _ ->
                    Just (qualified (nameOf row))

        expected =
            List.sort (List.filterMap obligation report.results)

        errors =
            if List.isEmpty entries then
                [ "No certificates supplied to replay" ]

            else if Dict.size index /= List.length entries then
                [ "Duplicate certificate names" ]

            else if Dict.keys index /= expected then
                [ "Certificate names do not cover the source obligations exactly" ]

            else
                []
    in
    { report | errors = report.errors ++ errors }


runProject : Num.Target -> Mode -> Bool -> List SourceFile -> VerifyReport
runProject target mode selfCheck files =
    let
        parsed =
            parseAllFiles files
    in
    case parsed |> Result.andThen (lowerFor target) of
        Err errs ->
            { program = Elm.preludeFor target

            -- fallback-ok: A parse error has no declaration rows and is retained in errors.
            , results = Result.map (invalidDeclarations errs) parsed |> Result.withDefault []
            , errors = errs
            }

        Ok ( initialProg, scripts ) ->
            let
                proofDecls =
                    scripts.declarations

                reject ( modName, name, reason ) =
                    failResult modName name TheoremProof "" reason

                inventory =
                    classify (Spec.program initialProg) proofDecls

                ( progAfterMeasures, measureResults ) =
                    processMeasures mode initialProg inventory.measures

                -- Pass 2: certifies theorem proofs in source order
                ( theoremResults, verifiedLemmas ) =
                    processTheorems mode progAfterMeasures inventory.theorems

                -- Pass 3: certifies `requires` call-site contracts across all app modules
                requiresResults =
                    processRequires mode progAfterMeasures scripts.closures verifiedLemmas inventory.contracts

                allResults =
                    measureResults ++ theoremResults ++ List.map reject scripts.rejected ++ requiresResults

                -- A signature is part of what we check. Changing it must
                -- never opt the bootstrap inventory out of validation.
                bootstrap =
                    let
                        names =
                            Set.fromList (List.map (.env >> .owner) proofDecls)

                        program =
                            Spec.program initialProg

                        inventoryPresent =
                            List.any (Tuple.first >> (\name -> Set.member name names)) Self.requirements

                        checkerModule =
                            List.any (\d -> d.modName == "CheckProof" || d.modName == "ElmProof") proofDecls
                    in
                    (Dict.member "Prover.Check.accept" program.funcs && inventoryPresent)
                        || (checkerModule && Dict.get "Prover.Check.accept" program.signatures == Just Self.acceptSignature)
            in
            { program = Spec.program progAfterMeasures
            , results = allResults
            , errors =
                if List.isEmpty allResults then
                    [ "No proof declarations found" ]

                else
                    []
            }
                |> (if selfCheck || bootstrap then
                        validateSelf

                    else
                        identity
                   )


{-| Self-verification entry point: runs `verifyProject`
over the actual `Prover.Elm`, `Prover.Typing`, `Prover.Spec`, `Prover.Check`, `ElmProof`, and
`CheckProof` source files, and requires that `CheckProof.acceptSound` produces
a closed opaque `Spec.Theorem` tying `Prover.Check.accept` to `Prover.Spec.derives`.
-}
verifySelfCheck : List SourceFile -> VerifyReport
verifySelfCheck =
    runProject Num.Exact Generate True


validateSelf : VerifyReport -> VerifyReport
validateSelf report =
    let
        goalOf row =
            case row of
                Verified proof ->
                    let
                        evidence =
                            details proof
                    in
                    Just ( qualified evidence.source, evidence.certificate.goal )

                Rejected _ _ _ _ ->
                    Nothing

                Registered _ _ ->
                    Nothing

        checked =
            Dict.fromList (List.filterMap goalOf report.results)

        require ( name, expected ) =
            if Dict.get name checked == Just expected then
                Nothing

            else
                Just ("Self-check requires the exact Spec-verified statement " ++ name)

        missing =
            List.filterMap require Self.requirements
                ++ (if Dict.get "Prover.Check.accept" report.program.signatures == Just Self.acceptSignature then
                        []

                    else
                        [ "Self-check requires the exact signature of Prover.Check.accept" ]
                   )
    in
    { report | errors = report.errors ++ missing }


{-| Parse and lower app modules into a checked environment.
-}
parseAndLower : List SourceFile -> Result (List String) Spec.Environment
parseAndLower files =
    parseAllFiles files
        |> Result.andThen lowerAllModules
        |> Result.andThen
            (\( env, scripts ) ->
                if List.isEmpty scripts.rejected then
                    Ok env

                else
                    Err (List.map (\( _, _, reason ) -> reason) scripts.rejected)
            )


processTheorems : Mode -> Spec.Environment -> List RawProofDecl -> ( List ProofResult, Dict String ClosedProof )
processTheorems mode prog decls =
    let
        verify decl ( acc, lemmas, curProg ) =
            let
                impl =
                    Node.value decl.func.declaration

                name =
                    Node.value impl.name

                body =
                    Node.value impl.expression

                env =
                    setLocals (Set.fromList decl.paramNames) decl.env

                fullName =
                    decl.env.owner

                failed nextProg goal msg =
                    ( failResult decl.modName name TheoremProof goal msg :: acc, lemmas, nextProg )
            in
            case extractTopGoalWarm curProg env decl.paramNames body of
                Err msg ->
                    failed curProg "" msg

                Ok ( nextProg, inner, goal ) ->
                    let
                        initial =
                            emptyCtx nextProg

                        ctx =
                            { initial
                                | lemmas = lemmas
                                , paramTypes = decl.paramTypes
                                , selfName = fullName
                                , selfParams = decl.paramNames
                            }
                    in
                    case
                        verifyObligation mode
                            nextProg
                            decl.modName
                            name
                            TheoremProof
                            goal
                            (\() -> buildTopTheorem ctx env decl.paramNames inner goal body)
                    of
                        Err msg ->
                            failed nextProg (Spec.formulaToString goal) msg

                        Ok proof ->
                            ( Verified proof :: acc
                            , Dict.insert fullName proof lemmas
                            , nextProg
                            )

        ( results, allLemmas, _ ) =
            List.foldl verify ( [], Dict.empty, prog ) decls
    in
    ( List.reverse results, allLemmas )
