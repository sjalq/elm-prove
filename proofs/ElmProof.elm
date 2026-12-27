module ElmProof exposing
    ( andShortCircuitFalse
    , boolIsValue
    , headsDistinctCtor
    , headsDistinctTrueFalse
    , ifFalseSteps
    , ifTrueSteps
    , intIsValue
    , lamIsValue
    , listAppendAssoc
    , listAppendEmpty
    , matchVar
    , matchWild
    , orShortCircuitTrue
    , rawRecordStable
    , stepRawMatchesIfTrue
    , stepTotalIntStuck
    , strictBeta
    , substIntInvariant
    )

{-| Formal proofs over the actual lowered `Prover.Elm` operational semantics.

Every claim in this file is ordinary Elm (`elm make` compiles it unchanged)
and is verified by `elm-prove self-check` through `Spec.replaySteps`.

-}

import Proof exposing (Proof, claim, equal, refl, rewrite)
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..), Program)


intIsValue : Program -> Int -> Proof
intIsValue prog n =
    claim (equal (Elm.isValue prog (EInt n)) True) refl


boolIsValue : Program -> Bool -> Proof
boolIsValue prog b =
    claim (equal (Elm.isValue prog (EBool b)) True) refl


lamIsValue : Program -> String -> Expr -> Proof
lamIsValue prog x body =
    claim (equal (Elm.isValue prog (ELam x body)) True) refl


ifTrueSteps : Program -> Expr -> Expr -> Proof
ifTrueSteps prog t f =
    claim (equal (Elm.stepTotal prog (EIf (EBool True) t f)) (Just t)) refl


ifFalseSteps : Program -> Expr -> Expr -> Proof
ifFalseSteps prog t f =
    claim (equal (Elm.stepTotal prog (EIf (EBool False) t f)) (Just f)) refl


andShortCircuitFalse : Program -> Expr -> Proof
andShortCircuitFalse prog rhs =
    claim (equal (Elm.stepTotal prog (EPrim PAnd [ EBool False, rhs ])) (Just (EBool False))) refl


orShortCircuitTrue : Program -> Expr -> Proof
orShortCircuitTrue prog rhs =
    claim (equal (Elm.stepTotal prog (EPrim POr [ EBool True, rhs ])) (Just (EBool True))) refl


stepTotalIntStuck : Program -> Int -> Proof
stepTotalIntStuck prog n =
    claim (equal (Elm.stepTotal prog (EInt n)) Nothing) refl


stepRawMatchesIfTrue : Program -> Expr -> Expr -> Proof
stepRawMatchesIfTrue prog t f =
    claim (equal (Elm.stepRaw prog (EIf (EBool True) t f)) (Just t)) refl


strictBeta : Program -> String -> Expr -> Expr -> Expr -> Proof
strictBeta prog x body t f =
    claim
        (equal (Elm.stepRaw prog (EApp (ELam x body) (EIf (EBool True) t f)))
            (Just (EApp (ELam x body) t))
        )
        refl


rawRecordStable : Program -> Int -> Int -> Proof
rawRecordStable prog x y =
    claim
        (equal (Elm.stepRaw prog (ERecord [ ( "z", EInt x ), ( "a", EInt y ) ])) Nothing)
        refl


matchWild : Expr -> Proof
matchWild val =
    claim (equal (Elm.matchPattern PWild val) (Just [])) refl


matchVar : String -> Expr -> Proof
matchVar x val =
    claim (equal (Elm.matchPattern (PVar x) val) (Just [ ( x, val ) ])) refl


headsDistinctTrueFalse : Proof
headsDistinctTrueFalse =
    claim (equal (Elm.headsDistinct (EBool True) (EBool False)) True) refl


headsDistinctCtor : Expr -> Proof
headsDistinctCtor x =
    claim (equal (Elm.headsDistinct (ECtor "Nothing" []) (ECtor "Just" [ x ])) True) refl


substIntInvariant : String -> Expr -> Int -> Proof
substIntInvariant x rep n =
    claim (equal (Elm.subst x rep (EInt n)) (EInt n)) refl


listAppendEmpty : List a -> Proof
listAppendEmpty xs =
    case xs of
        [] ->
            claim (equal (List.append [] []) []) refl

        h :: t ->
            claim (equal (List.append (h :: t) []) (h :: t))
                (rewrite (listAppendEmpty t) refl)


listAppendAssoc : List a -> List a -> List a -> Proof
listAppendAssoc xs ys zs =
    case xs of
        [] ->
            claim (equal (List.append (List.append [] ys) zs) (List.append [] (List.append ys zs))) refl

        h :: t ->
            claim (equal (List.append (List.append (h :: t) ys) zs) (List.append (h :: t) (List.append ys zs)))
                (rewrite (listAppendAssoc t ys zs) refl)
