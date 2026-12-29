module CheckProof exposing (..)

{-| Theorems about the source of Prover.Check.

An incremental fact is an opaque theorem. Expansion interprets indices in
a table, and a failed expansion cannot be a derivation. The fold invariant
below quantifies over the whole incoming state, including failure. The
acceptance theorem quantifies over all goals and all certificates.

-}

import Array exposing (Array)
import Proof exposing (Proof, auto, byCases, claim, equal, forAll, implies, refl, rewrite, terminatesBy, use)
import Prover.Check as Check exposing (CertNode(..), Certificate)
import Prover.Elm as Elm exposing (Binder, Expr)
import Prover.Spec as Spec exposing (Environment, Formula(..), IntAxiom, Rule(..), Theorem)


ticksTerminate : Int -> List () -> Proof
ticksTerminate remaining acc =
    terminatesBy (Check.ticks remaining acc) remaining


reduceZero : Environment -> Expr -> Proof
reduceZero prog expr =
    claim (equal (Check.reduce 0 prog expr) expr) refl


reduceStepsZero : Environment -> Expr -> Proof
reduceStepsZero prog expr =
    claim (equal (Check.reductionSteps 0 prog expr) [ ( RRefl expr, [] ) ]) refl


{-| For arbitrary programs and inputs replay can fail, including when
the input itself is ill-typed. A successful reduction must produce the
opaque proof of the exact requested endpoint.
-}
reduceSound : Int -> Environment -> Expr -> Proof
reduceSound fuel prog expr =
    claim
        (equal (Check.replayReduce fuel prog expr)
            (if Elm.validFuel fuel then
                Spec.prove prog (FEq expr (Check.reduce fuel prog expr)) (Check.reductionSteps fuel prog expr)

             else
                Nothing
            )
        )
        refl


reduceProjection : Int -> Environment -> Expr -> Proof
reduceProjection fuel prog expr =
    claim
        (equal (Check.reduce fuel prog expr)
            (case Check.expandReduceChain prog fuel expr 0 of
                ( _, _, end ) ->
                    end
            )
        )
        refl


traceProjection : Int -> Environment -> Expr -> Proof
traceProjection fuel prog expr =
    claim
        (equal (Check.reductionSteps fuel prog expr)
            (case Check.expandReduceChain prog fuel expr 0 of
                ( steps, _, _ ) ->
                    steps
            )
        )
        refl


theoremFactIdentity : Theorem -> Proof
theoremFactIdentity theorem =
    claim (equal (Check.theoremFact theorem) theorem) refl


factsOfIdentity : Array Theorem -> Proof
factsOfIdentity table =
    claim (equal (Check.factsOf table) table) refl


factsOfLength : Array Theorem -> Proof
factsOfLength table =
    claim (equal (Array.length (Check.factsOf table)) (Array.length table))
        (rewrite (factsOfIdentity table) refl)


factsOfPush : Theorem -> Array Theorem -> Proof
factsOfPush theorem table =
    claim
        (equal (Check.factsOf (Array.push theorem table))
            (Array.push (Check.theoremFact theorem) (Check.factsOf table))
        )
        (rewrite (factsOfIdentity (Array.push theorem table))
            (rewrite (theoremFactIdentity theorem)
                (rewrite (factsOfIdentity table) refl)
            )
        )


factsOfGet : Int -> Array Theorem -> Proof
factsOfGet i table =
    claim (equal (Array.get i (Check.factsOf table)) (Array.get i table))
        (rewrite (factsOfIdentity table) refl)


checkNodeSound : Environment -> Array Theorem -> CertNode -> Proof
checkNodeSound prog table node =
    claim (equal (Check.checkNode prog (Check.factsOf table) node) (Check.replayNode prog table node))
        (rewrite (factsOfIdentity table) refl)


foldNodesSound : Environment -> Array Theorem -> List CertNode -> Proof
foldNodesSound prog table nodes =
    claim (equal (Check.foldNodes prog (Check.factsOf table) nodes) (Check.replayNodes prog table nodes))
        (rewrite (factsOfIdentity table) refl)


replayNodeSound : Environment -> Array Theorem -> CertNode -> Proof
replayNodeSound prog table node =
    claim
        (equal (Check.replayNode prog table node)
            (let
                base =
                    Array.length table

                lookup i =
                    if i < 0 || i >= base then
                        Nothing

                    else
                        Just i
             in
             case Check.expandUsing prog lookup base node of
                Nothing ->
                    Nothing

                Just ( added, _ ) ->
                    Spec.replayStepsLoop prog added table Nothing
            )
        )
        refl


expandOneNodeSound : Environment -> Array Int -> Int -> CertNode -> Proof
expandOneNodeSound prog indices base node =
    claim
        (equal (Check.expandOneNode prog indices base node)
            (Check.expandUsing prog (\i -> Array.get i indices) base node)
        )
        refl


singleSound : Int -> Rule -> List Int -> Proof
singleSound base rule premises =
    claim (equal (Check.single base rule premises) (Just ( [ ( rule, premises ) ], base ))) refl


{-| Primitive node refinement. The lookup function is arbitrary, so the
same equations cover both local replay and whole-certificate expansion.
-}
expandTrueIntro : Environment -> (Int -> Maybe Int) -> Int -> Proof
expandTrueIntro prog lookup base =
    claim (equal (Check.expandUsing prog lookup base NTrueIntro) (Just ( [ ( RTrueIntro, [] ) ], base ))) refl


expandAssume : Environment -> (Int -> Maybe Int) -> Int -> Formula -> Proof
expandAssume prog lookup base p =
    claim (equal (Check.expandUsing prog lookup base (NAssume p)) (Just ( [ ( RAssume p, [] ) ], base ))) refl


expandDischarge : Environment -> (Int -> Maybe Int) -> Int -> Formula -> Int -> Proof
expandDischarge prog lookup base p i =
    claim (equal (Check.expandUsing prog lookup base (NDischarge p i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RDischarge p) [ si ]))) refl


expandModusPonens : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Proof
expandModusPonens prog lookup base i j =
    claim (equal (Check.expandUsing prog lookup base (NModusPonens i j)) (Maybe.map2 (\si sj -> ( [ ( RModusPonens, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandAndIntro : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Proof
expandAndIntro prog lookup base i j =
    claim (equal (Check.expandUsing prog lookup base (NAndIntro i j)) (Maybe.map2 (\si sj -> ( [ ( RAndIntro, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandAndLeft : Environment -> (Int -> Maybe Int) -> Int -> Int -> Proof
expandAndLeft prog lookup base i =
    claim (equal (Check.expandUsing prog lookup base (NAndLeft i)) (lookup i |> Maybe.andThen (\si -> Check.single base RAndLeft [ si ]))) refl


expandAndRight : Environment -> (Int -> Maybe Int) -> Int -> Int -> Proof
expandAndRight prog lookup base i =
    claim (equal (Check.expandUsing prog lookup base (NAndRight i)) (lookup i |> Maybe.andThen (\si -> Check.single base RAndRight [ si ]))) refl


expandOrLeft : Environment -> (Int -> Maybe Int) -> Int -> Formula -> Int -> Proof
expandOrLeft prog lookup base q i =
    claim (equal (Check.expandUsing prog lookup base (NOrLeft q i)) (lookup i |> Maybe.andThen (\si -> Check.single base (ROrLeft q) [ si ]))) refl


expandOrRight : Environment -> (Int -> Maybe Int) -> Int -> Formula -> Int -> Proof
expandOrRight prog lookup base p i =
    claim (equal (Check.expandUsing prog lookup base (NOrRight p i)) (lookup i |> Maybe.andThen (\si -> Check.single base (ROrRight p) [ si ]))) refl


expandOrElim : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Int -> Proof
expandOrElim prog lookup base i j k =
    claim (equal (Check.expandUsing prog lookup base (NOrElim i j k)) (Maybe.map3 (\si sj sk -> ( [ ( ROrElim, [ si, sj, sk ] ) ], base )) (lookup i) (lookup j) (lookup k))) refl


expandNotIntro : Environment -> (Int -> Maybe Int) -> Int -> Formula -> Int -> Proof
expandNotIntro prog lookup base p i =
    claim (equal (Check.expandUsing prog lookup base (NNotIntro p i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RNotIntro p) [ si ]))) refl


expandNotElim : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Proof
expandNotElim prog lookup base i j =
    claim (equal (Check.expandUsing prog lookup base (NNotElim i j)) (Maybe.map2 (\si sj -> ( [ ( RNotElim, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandExFalso : Environment -> (Int -> Maybe Int) -> Int -> Formula -> Int -> Proof
expandExFalso prog lookup base q i =
    claim (equal (Check.expandUsing prog lookup base (NExFalso q i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RExFalso q) [ si ]))) refl


expandRefl : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Proof
expandRefl prog lookup base e =
    claim (equal (Check.expandUsing prog lookup base (NRefl e)) (Just ( [ ( RRefl e, [] ) ], base ))) refl


expandSym : Environment -> (Int -> Maybe Int) -> Int -> Int -> Proof
expandSym prog lookup base i =
    claim (equal (Check.expandUsing prog lookup base (NSym i)) (lookup i |> Maybe.andThen (\si -> Check.single base RSym [ si ]))) refl


expandTrans : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Proof
expandTrans prog lookup base i j =
    claim (equal (Check.expandUsing prog lookup base (NTrans i j)) (Maybe.map2 (\si sj -> ( [ ( RTrans, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandStepTotal : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Proof
expandStepTotal prog lookup base e =
    claim (equal (Check.expandUsing prog lookup base (NStepTotal e)) (Just ( [ ( RStepTotal e, [] ) ], base ))) refl


expandStepRaw : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Proof
expandStepRaw prog lookup base e =
    claim (equal (Check.expandUsing prog lookup base (NStepRaw e)) (Just ( [ ( RStepRaw e, [] ) ], base ))) refl


expandDelta : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Proof
expandDelta prog lookup base e =
    claim (equal (Check.expandUsing prog lookup base (NDelta e)) (Just ( [ ( RDelta e, [] ) ], base ))) refl


expandEvalRefl : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Proof
expandEvalRefl prog lookup base e =
    claim (equal (Check.expandUsing prog lookup base (NEvalRefl e)) (Just ( [ ( REvalRefl e, [] ) ], base ))) refl


expandEvalTrans : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Proof
expandEvalTrans prog lookup base i j =
    claim (equal (Check.expandUsing prog lookup base (NEvalTrans i j)) (Maybe.map2 (\si sj -> ( [ ( REvalTrans, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandFinish : Environment -> (Int -> Maybe Int) -> Int -> Int -> Proof
expandFinish prog lookup base i =
    claim (equal (Check.expandUsing prog lookup base (NFinish i)) (lookup i |> Maybe.andThen (\si -> Check.single base RFinish [ si ]))) refl


expandSubst : Environment -> (Int -> Maybe Int) -> Int -> String -> Formula -> Int -> Int -> Proof
expandSubst prog lookup base v t i j =
    claim (equal (Check.expandUsing prog lookup base (NSubst v t i j)) (Maybe.map2 (\si sj -> ( [ ( RSubst v t, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandCtorDisj : Environment -> (Int -> Maybe Int) -> Int -> Int -> Proof
expandCtorDisj prog lookup base i =
    claim (equal (Check.expandUsing prog lookup base (NCtorDisj i)) (lookup i |> Maybe.andThen (\si -> Check.single base RCtorDisj [ si ]))) refl


expandCtorInj : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Proof
expandCtorInj prog lookup base f i =
    claim (equal (Check.expandUsing prog lookup base (NCtorInj f i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RCtorInj f) [ si ]))) refl


expandForAllIntro : Environment -> (Int -> Maybe Int) -> Int -> Binder -> Int -> Proof
expandForAllIntro prog lookup base x i =
    claim (equal (Check.expandUsing prog lookup base (NForAllIntro x i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RForAllIntro x) [ si ]))) refl


expandForAllElim : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Int -> Proof
expandForAllElim prog lookup base e i =
    claim (equal (Check.expandUsing prog lookup base (NForAllElim e i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RForAllElim e) [ si ]))) refl


expandExistsIntro : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Binder -> Formula -> Int -> Proof
expandExistsIntro prog lookup base e x b i =
    claim (equal (Check.expandUsing prog lookup base (NExistsIntro e x b i)) (lookup i |> Maybe.andThen (\si -> Check.single base (RExistsIntro e x b) [ si ]))) refl


expandInduct : Environment -> (Int -> Maybe Int) -> Int -> String -> Binder -> Formula -> List ( String, List String ) -> List Int -> Proof
expandInduct prog lookup base tn vn b cv idxs =
    claim (equal (Check.expandUsing prog lookup base (NInduct tn vn b cv idxs)) (Check.lookupAll lookup idxs |> Maybe.andThen (\mapped -> Check.single base (RInduct tn vn b cv) mapped))) refl


expandNatInduct : Environment -> (Int -> Maybe Int) -> Int -> String -> Formula -> Int -> Int -> Proof
expandNatInduct prog lookup base vn b i j =
    claim (equal (Check.expandUsing prog lookup base (NNatInduct vn b i j)) (Maybe.map2 (\si sj -> ( [ ( RNatInduct vn b, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandBoolCases : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Int -> Int -> Proof
expandBoolCases prog lookup base e i j =
    claim (equal (Check.expandUsing prog lookup base (NBoolCases e i j)) (Maybe.map2 (\si sj -> ( [ ( RBoolCases e, [ si, sj ] ) ], base )) (lookup i) (lookup j))) refl


expandIntAxiom : Environment -> (Int -> Maybe Int) -> Int -> IntAxiom -> Proof
expandIntAxiom prog lookup base ax =
    claim (equal (Check.expandUsing prog lookup base (NIntAxiom ax)) (Just ( [ ( RIntAxiom ax, [] ) ], base ))) refl


expandCompute : Environment -> (Int -> Maybe Int) -> Int -> Int -> Int -> Expr -> Expr -> Proof
expandCompute prog lookup base left right a b =
    claim
        (equal (Check.expandUsing prog lookup base (NCompute left right a b))
            (if not (Elm.validFuel left && Elm.validFuel right) then
                Nothing

             else
                Check.computeExpansion prog base left right a b
            )
        )
        refl


{-| Both endpoints must coincide. The final two primitive steps reverse
the right chain and join it to the left chain at the exact trace indices.
-}
computeSound : Environment -> Int -> Int -> Int -> Expr -> Expr -> Proof
computeSound prog base left right a b =
    claim
        (equal (Check.computeExpansion prog base left right a b)
            (let
                ( ls, li, x ) =
                    Check.expandReduceChain prog left a base

                ( rs, ri, y ) =
                    Check.expandReduceChain prog right b (base + List.length ls)
             in
             if not (Elm.equivalent x y) then
                Nothing

             else
                let
                    sym =
                        base + List.length ls + List.length rs

                    last =
                        sym + 1
                in
                Just ( ls ++ rs ++ [ ( RSym, [ ri ] ), ( RTrans, [ li, sym ] ) ], last )
            )
        )
        refl


rejectNegativeLeft : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Expr -> Proof
rejectNegativeLeft prog lookup base a b =
    claim (equal (Check.expandUsing prog lookup base (NCompute -1 0 a b)) Nothing) refl


rejectNegativeRight : Environment -> (Int -> Maybe Int) -> Int -> Expr -> Expr -> Proof
rejectNegativeRight prog lookup base a b =
    claim (equal (Check.expandUsing prog lookup base (NCompute 0 -1 a b)) Nothing) refl


{-| Failure propagates, a successful node advances the primitive index
by its exact number of steps, and only the final index can be published.
-}
transitionSound : Environment -> CertNode -> Maybe Check.Trace -> Proof
transitionSound prog node state =
    claim
        (equal (Check.expandStep prog node state)
            (case state of
                Nothing ->
                    Nothing

                Just trace ->
                    case Check.expandOneNode prog trace.indices trace.next node of
                        Nothing ->
                            Nothing

                        Just ( added, resultIdx ) ->
                            let
                                next =
                                    trace.next + List.length added
                            in
                            if next > 1048576 || resultIdx /= next - 1 then
                                Nothing

                            else
                                Just
                                    { indices = Array.push resultIdx trace.indices
                                    , reversed = List.reverse added ++ trace.reversed
                                    , next = next
                                    }
            )
        )
        refl


traceSound : Environment -> List CertNode -> Array Int -> List ( Rule, List Int ) -> Int -> Proof
traceSound prog nodes indices steps next =
    claim
        (equal (Check.expandNodesLoop prog nodes indices steps next)
            (Maybe.map (\trace -> List.reverse trace.reversed)
                (Check.expandFold prog nodes (Just { indices = indices, reversed = steps, next = next }))
            )
        )
        refl


{-| The actual tail-recursive expansion simulates the left fold from
EVERY incoming table, index, reversed primitive trace or failure. The
cons step specializes the IH at the successor state, without assuming
that the node checked successfully.
-}
expandFoldSound : Environment -> List CertNode -> Proof
expandFoldSound prog nodes =
    case nodes of
        [] ->
            claim
                (forAll
                    (\state ->
                        equal (Check.expandFold prog [] state)
                            (List.foldl (Check.expandStep prog) state [])
                    )
                )
                refl

        node :: rest ->
            claim
                (forAll
                    (\state ->
                        equal (Check.expandFold prog (node :: rest) state)
                            (List.foldl (Check.expandStep prog) state (node :: rest))
                    )
                )
                (use (expandFoldSound prog rest))


foldAt : Environment -> List CertNode -> Maybe Check.Trace -> Proof
foldAt prog nodes state =
    claim
        (equal (Check.expandFold prog nodes state)
            (List.foldl (Check.expandStep prog) state nodes)
        )
        (use (expandFoldSound prog nodes))


expansionSound : Environment -> Certificate -> Proof
expansionSound prog cert =
    claim
        (equal (Check.expandToSpec prog cert)
            (Check.expandNodesLoop prog cert.nodes Array.empty [] 0)
        )
        refl


expandedTrace : Environment -> Certificate -> Proof
expandedTrace prog cert =
    claim
        (equal (Check.expandToSpec prog cert)
            (Maybe.map (\trace -> List.reverse trace.reversed)
                (List.foldl (Check.expandStep prog)
                    (Just { indices = Array.empty, reversed = [], next = 0 })
                    cert.nodes
                )
            )
        )
        (rewrite (expansionSound prog cert)
            (rewrite (traceSound prog cert.nodes Array.empty [] 0)
                (rewrite (foldAt prog cert.nodes (Just { indices = Array.empty, reversed = [], next = 0 })) refl)
            )
        )


emptyRejected : Environment -> Formula -> Proof
emptyRejected prog goal =
    claim (equal (Spec.derives prog goal []) False) refl


deriveSound : Environment -> Formula -> List ( Rule, List Int ) -> Proof
deriveSound prog goal steps =
    claim
        (equal (Spec.derives prog goal steps)
            (case Spec.prove prog goal steps of
                Just _ ->
                    True

                Nothing ->
                    False
            )
        )
        refl


proveSound : Environment -> Formula -> List ( Rule, List Int ) -> Proof
proveSound prog goal steps =
    claim
        (equal (Spec.prove prog goal steps)
            (case Spec.replaySteps prog steps of
                Just theorem ->
                    if Spec.closed goal theorem then
                        Just theorem

                    else
                        Nothing

                Nothing ->
                    Nothing
            )
        )
        refl


acceptDefinition : Environment -> Formula -> Certificate -> Proof
acceptDefinition prog goal cert =
    claim
        (equal (Check.accept prog goal cert)
            (if cert.goal /= goal then
                False

             else
                Spec.derives prog goal (Maybe.withDefault [] (Check.expandToSpec prog cert))
            )
        )
        refl


{-| The refinement from arbitrary certificates to an independently
folded primitive trace uses the induction hypothesis at every successor
state, including the failure state.
-}
acceptFoldSound : Environment -> Formula -> Certificate -> Proof
acceptFoldSound prog goal cert =
    claim
        (implies (equal (Check.accept prog goal cert) True)
            (equal
                (Spec.derives prog
                    goal
                    (Maybe.withDefault []
                        (Maybe.map (\trace -> List.reverse trace.reversed)
                            (List.foldl (Check.expandStep prog)
                                (Just { indices = Array.empty, reversed = [], next = 0 })
                                cert.nodes
                            )
                        )
                    )
                )
                True
            )
        )
        (rewrite (acceptDefinition prog goal cert)
            (rewrite (expandedTrace prog cert) (byCases (cert.goal /= goal) auto auto))
        )


{-| Universal soundness. No restriction on the number or kind of nodes,
the referenced indices, the declared goal, or the program being checked.
-}
acceptSound : Environment -> Formula -> Certificate -> Proof
acceptSound prog goal cert =
    claim
        (implies (equal (Check.accept prog goal cert) True)
            (equal (Spec.derives prog goal (Maybe.withDefault [] (Check.expandToSpec prog cert))) True)
        )
        (rewrite (expandedTrace prog cert) (use (acceptFoldSound prog goal cert)))
