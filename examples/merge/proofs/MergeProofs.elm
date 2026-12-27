module MergeProofs exposing
    ( countDownNonPos
    , countDownTerminates
    , countDownZero
    , weaveEmptyLeft
    , weaveEmptyRight
    , weaveTerminates
    )

import Merge
import Proof exposing (Proof, auto, claim, equal, refl, terminatesBy, when)


weaveTerminates : List Int -> List Int -> Proof
weaveTerminates xs ys =
    terminatesBy (Merge.weave xs ys) (List.length xs + List.length ys)


countDownTerminates : Int -> Int -> Proof
countDownTerminates n acc =
    terminatesBy (Merge.countDown n acc) n


weaveEmptyLeft : List Int -> Proof
weaveEmptyLeft ys =
    claim (equal (Merge.weave [] ys) ys) refl


weaveEmptyRight : List Int -> Proof
weaveEmptyRight xs =
    case xs of
        [] ->
            claim (equal (Merge.weave [] []) []) refl

        x :: xt ->
            claim (equal (Merge.weave (x :: xt) []) (x :: xt)) refl


countDownZero : Int -> Proof
countDownZero acc =
    claim (equal (Merge.countDown 0 acc) acc) refl


countDownNonPos : Int -> Int -> Proof
countDownNonPos n acc =
    when (n <= 0)
        (claim (equal (Merge.countDown n acc) acc) auto)
