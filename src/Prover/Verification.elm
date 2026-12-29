module Prover.Verification exposing (ClosedProof, Draft, Kind(..), Mode(..), Name, Origins, ProofError(..), ProofResult(..), Status(..), VerifyReport, details, failResult, nameOf, qualified, registration, status, succeeded, verifyObligation)

{-| The sole transition from a candidate certificate to reusable evidence.
A registration has no proof. A successful proof carries a closed theorem for
the source goal and the exact certificate that produced it.
-}

import Array
import Dict exposing (Dict)
import Prover.Check as Check exposing (CertNode(..), Certificate)
import Prover.Elm exposing (Expr(..), Program, Requirement(..), Sort(..))
import Prover.Spec as Spec exposing (Formula(..), Theorem)
import Prover.Typing as Typing


type Mode
    = Generate
    | Replay (Dict String Certificate)


type Kind
    = TheoremProof
    | Measure
    | Contract


type alias Name =
    { moduleName : String, name : String }


type ProofResult
    = Rejected Name Kind String String
    | Registered Name String
    | Verified ClosedProof


type ClosedProof
    = ClosedProof Evidence


type alias Evidence =
    { source : Name
    , kind : Kind
    , certificate : Certificate
    , theorem : Theorem
    , origins : Origins
    , specStepCount : Int
    }


details : ClosedProof -> Evidence
details (ClosedProof evidence) =
    evidence


nameOf : ProofResult -> Name
nameOf result =
    case result of
        Rejected source _ _ _ ->
            source

        Registered source _ ->
            source

        Verified (ClosedProof evidence) ->
            evidence.source


qualified : Name -> String
qualified source =
    source.moduleName ++ "." ++ source.name


type alias VerifyReport =
    { program : Program
    , results : List ProofResult
    , errors : List String
    }


type Status
    = Proved
    | RegisteredOnly
    | Unproved
    | Invalid


status : VerifyReport -> Status
status report =
    let
        add result current =
            case result of
                Rejected _ _ _ _ ->
                    Unproved

                Registered _ _ ->
                    current

                Verified _ ->
                    if current == RegisteredOnly then
                        Proved

                    else
                        current
    in
    if List.isEmpty report.results || not (List.isEmpty report.errors) then
        Invalid

    else
        List.foldl add RegisteredOnly report.results


succeeded : VerifyReport -> Bool
succeeded =
    status >> (==) Proved


type alias Origins =
    Dict Int ( String, Int )


type alias Draft =
    { certificate : Certificate, origins : Origins }


type ProofError
    = HoleError Formula (List Formula)
    | Failure String


verifyObligation : Mode -> Spec.Environment -> String -> String -> Kind -> Formula -> (() -> Result ProofError Draft) -> Result String ClosedProof
verifyObligation mode prog modName name kind goal make =
    let
        source =
            Name modName name

        candidate =
            case mode of
                Generate ->
                    make () |> Result.mapError errorToString

                Replay entries ->
                    Dict.get (qualified source) entries
                        |> Maybe.map (\cert -> Draft (restoreBinders prog goal cert) Dict.empty)
                        |> Result.fromMaybe "Missing certificate for source obligation"

        verify draft =
            if draft.certificate.goal /= goal then
                Err "Certificate goal differs from source obligation"

            else
                Check.expandToSpec prog draft.certificate
                    |> Maybe.andThen
                        (\steps ->
                            Spec.prove prog goal steps
                                |> Maybe.map
                                    (\theorem ->
                                        ClosedProof
                                            { source = source
                                            , kind = kind
                                            , certificate = draft.certificate
                                            , theorem = theorem
                                            , origins = draft.origins
                                            , specStepCount = List.length steps
                                            }
                                    )
                        )
                    |> Result.fromMaybe "Check.accept rejected certificate for the source obligation"
    in
    Result.andThen verify candidate


{-| The old frontend defaulted number to Int and numbered implicit rows
without a prefix. Walk the actual introduction edges, keeping all
indices and terms. Require the original proof to close, then
verifyObligation checks the new proof at the full source domain.
-}
restoreBinders : Spec.Environment -> Formula -> Certificate -> Certificate
restoreBinders prog goal cert =
    let
        historical sort =
            case sort of
                Restricted Numeric _ ->
                    Typing.int

                Fields row fields ->
                    Fields (Maybe.map (String.replace "?row:" "?") row) (List.map (Tuple.mapSecond historical) fields)

                Named name args ->
                    Named name (List.map historical args)

                -- fallback-ok: Every other sort must be identical.
                _ ->
                    sort

        compatible current previous =
            let
                sameBinder x old =
                    x.name == old.name && (x.sort == old.sort || historical x.sort == old.sort)
            in
            case ( current, previous ) of
                ( FForAll x a, FForAll old p ) ->
                    sameBinder x old && compatible a p

                ( FExists x a, FExists old p ) ->
                    sameBinder x old && compatible a p

                ( FAnd a b, FAnd p q ) ->
                    compatible a p && compatible b q

                ( FOr a b, FOr p q ) ->
                    compatible a p && compatible b q

                ( FImplies a b, FImplies p q ) ->
                    compatible a p && compatible b q

                ( FNot a, FNot p ) ->
                    compatible a p

                -- fallback-ok: Terms, connectives and names may never migrate.
                _ ->
                    current == previous

        assumption changes node =
            case node of
                NAssume p ->
                    case Dict.get (Spec.formulaKey p) changes of
                        Just a ->
                            NAssume a

                        Nothing ->
                            node

                -- fallback-ok: Only assumptions reference discharged premises here.
                _ ->
                    node

        addInductionHyps old prev nextBinder nextBody vars changes =
            let
                addPair ( oldH, newH ) acc =
                    if oldH == newH then
                        acc

                    else
                        Dict.insert (Spec.formulaKey oldH) newH acc

                addCtor ( ctorName, fields ) acc =
                    let
                        oldHyps =
                            Spec.inductionHypotheses (Spec.program prog) old prev ctorName fields |> List.map Tuple.second

                        newHyps =
                            Spec.inductionHypotheses (Spec.program prog) nextBinder nextBody ctorName fields |> List.map Tuple.second
                    in
                    List.foldl addPair acc (List.map2 Tuple.pair oldHyps newHyps)
            in
            List.foldl addCtor changes vars

        migrateInducts migrated changes nodes =
            let
                step node ( accChanges, accNodes ) =
                    case node of
                        NForAllElim (EVar v) k ->
                            case ( Dict.get v migrated, Array.get k accNodes ) of
                                ( Just newSort, Just (NInduct tn old body vars branches) ) ->
                                    if old.sort /= newSort && historical newSort == old.sort then
                                        let
                                            updated =
                                                { old | sort = newSort }
                                        in
                                        ( addInductionHyps old body updated body vars accChanges
                                        , Array.set k (NInduct tn updated body vars branches) accNodes
                                        )

                                    else
                                        ( accChanges, accNodes )

                                -- fallback-ok: Only eliminations of migrated induction nodes are rewritten here.
                                _ ->
                                    ( accChanges, accNodes )

                        -- fallback-ok: Other proof nodes do not introduce induction eliminations.
                        _ ->
                            ( accChanges, accNodes )

                ( finalChanges, finalNodes ) =
                    Array.foldl step ( changes, nodes ) nodes
            in
            Array.map (assumption finalChanges) finalNodes

        restore fuel seen migrated changes pending nodes =
            if fuel <= 0 then
                Nothing

            else
                case pending of
                    [] ->
                        Just (migrateInducts migrated changes nodes)

                    ( current, previous, index ) :: rest ->
                        if current == previous then
                            restore (fuel - 1) seen migrated changes rest nodes

                        else
                            case Dict.get index seen of
                                Just existing ->
                                    if existing == current then
                                        restore (fuel - 1) seen migrated changes rest nodes

                                    else
                                        Nothing

                                Nothing ->
                                    let
                                        nextFuel =
                                            fuel - 1

                                        nextSeen =
                                            Dict.insert index current seen
                                    in
                                    case ( current, previous, Array.get index nodes ) of
                                        ( FForAll x p, FForAll old q, Just (NForAllIntro _ i) ) ->
                                            let
                                                nextMigrated =
                                                    if x.sort /= old.sort then
                                                        Dict.insert x.name x.sort migrated

                                                    else
                                                        migrated
                                            in
                                            restore nextFuel nextSeen nextMigrated changes (( p, q, i ) :: rest) (Array.set index (NForAllIntro x i) nodes)

                                        ( FForAll x body, FForAll old prev, Just (NInduct tn _ _ vars branches) ) ->
                                            if x.name == old.name && List.length vars == List.length branches then
                                                let
                                                    nextMigrated =
                                                        if x.sort /= old.sort then
                                                            Dict.insert x.name x.sort migrated

                                                        else
                                                            migrated

                                                    nextChanges =
                                                        addInductionHyps old prev x body vars changes

                                                    branch ( ctorName, fields ) branchIdx =
                                                        let
                                                            pattern =
                                                                ECtor ctorName (List.map EVar fields)
                                                        in
                                                        ( Spec.substFormula x.name pattern body
                                                        , Spec.substFormula old.name pattern prev
                                                        , branchIdx
                                                        )
                                                in
                                                restore nextFuel
                                                    nextSeen
                                                    nextMigrated
                                                    nextChanges
                                                    (List.map2 branch vars branches ++ rest)
                                                    (Array.set index (NInduct tn x body vars branches) nodes)

                                            else
                                                Nothing

                                        ( FAnd a b, FAnd p q, Just (NAndIntro i j) ) ->
                                            restore nextFuel nextSeen migrated changes (( a, p, i ) :: ( b, q, j ) :: rest) nodes

                                        ( FOr a b, FOr p _, Just (NOrLeft _ i) ) ->
                                            restore nextFuel nextSeen migrated changes (( a, p, i ) :: rest) (Array.set index (NOrLeft b i) nodes)

                                        ( FOr a b, FOr _ q, Just (NOrRight _ i) ) ->
                                            restore nextFuel nextSeen migrated changes (( b, q, i ) :: rest) (Array.set index (NOrRight a i) nodes)

                                        ( FImplies a b, FImplies p q, Just (NDischarge _ i) ) ->
                                            restore nextFuel nextSeen migrated (Dict.insert (Spec.formulaKey p) a changes) (( b, q, i ) :: rest) (Array.set index (NDischarge a i) nodes)

                                        ( FNot a, FNot p, Just (NNotIntro _ i) ) ->
                                            restore nextFuel
                                                nextSeen
                                                migrated
                                                (Dict.insert (Spec.formulaKey p) a changes)
                                                (( FImplies a FFalse, FImplies p FFalse, i ) :: rest)
                                                (Array.set index (NNotIntro a i) nodes)

                                        ( FExists x body, FExists old prev, Just (NExistsIntro witness _ _ i) ) ->
                                            let
                                                nextMigrated =
                                                    if x.sort /= old.sort then
                                                        Dict.insert x.name x.sort migrated

                                                    else
                                                        migrated
                                            in
                                            restore nextFuel
                                                nextSeen
                                                nextMigrated
                                                changes
                                                (( Spec.substFormula x.name witness body, Spec.substFormula old.name witness prev, i ) :: rest)
                                                (Array.set index (NExistsIntro witness x body i) nodes)

                                        ( _, _, Just (NExFalso _ i) ) ->
                                            restore nextFuel nextSeen migrated changes rest (Array.set index (NExFalso current i) nodes)

                                        ( _, _, Just (NBoolCases _ i j) ) ->
                                            restore nextFuel nextSeen migrated changes (( current, previous, i ) :: ( current, previous, j ) :: rest) nodes

                                        ( _, _, Just (NForAllElim (EVar v) k) ) ->
                                            case Array.get k nodes of
                                                Just (NInduct _ old prev _ _) ->
                                                    let
                                                        nextSort =
                                                            case Dict.get v migrated of
                                                                Just migratedSort ->
                                                                    if historical migratedSort == old.sort then
                                                                        migratedSort

                                                                    else
                                                                        old.sort

                                                                Nothing ->
                                                                    old.sort

                                                        nextBody =
                                                            if old.name == v then
                                                                current

                                                            else
                                                                Spec.substFormula v (EVar old.name) current
                                                    in
                                                    if Spec.substFormula old.name (EVar v) prev == previous then
                                                        restore nextFuel nextSeen migrated changes (( FForAll { old | sort = nextSort } nextBody, FForAll old prev, k ) :: rest) nodes

                                                    else
                                                        Nothing

                                                -- fallback-ok: Only variable eliminations of induction nodes migrate binders here.
                                                _ ->
                                                    Nothing

                                        -- fallback-ok: An unrelated goal change is never a binder migration.
                                        _ ->
                                            Nothing
    in
    if cert.goal == goal || not (Check.accept prog cert.goal cert && compatible goal cert.goal) then
        cert

    else
        case restore 65536 Dict.empty Dict.empty Dict.empty [ ( goal, cert.goal, List.length cert.nodes - 1 ) ] (Array.fromList cert.nodes) of
            Just nodes ->
                Certificate goal (Array.toList nodes)

            Nothing ->
                cert


registration : String -> String -> String -> ProofResult
registration modName name =
    Registered (Name modName name)


failResult : String -> String -> Kind -> String -> String -> ProofResult
failResult modName name =
    Rejected (Name modName name)


errorToString : ProofError -> String
errorToString err =
    case err of
        Failure s ->
            s

        HoleError goal hyps ->
            let
                hypText =
                    if List.isEmpty hyps then
                        "  (none)"

                    else
                        String.join "\n" (List.map (\h -> "  - " ++ Spec.formulaToString h) hyps)
            in
            "Unfinished proof hole (`Proof.todo`):\nGoal:\n  "
                ++ Spec.formulaToString goal
                ++ "\nHypotheses:\n"
                ++ hypText
