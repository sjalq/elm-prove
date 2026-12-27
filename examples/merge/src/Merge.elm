module Merge exposing
    ( countDown
    , weave
    )

{-| Non-structural recursive Elm functions certified via `Proof.terminatesBy`.
-}


{-| Alternating merge that swaps its two list arguments on every recursive call.
No single argument strictly decreases structurally, so `weave` requires the
sum measure `List.length xs + List.length ys`.
-}
weave : List Int -> List Int -> List Int
weave xs ys =
    case xs of
        [] ->
            ys

        x :: xt ->
            x :: weave ys xt


{-| Non-structural integer countdown recursion, certified by measure `n`.
-}
countDown : Int -> Int -> Int
countDown n acc =
    if n <= 0 then
        acc

    else
        countDown (n - 1) (acc + 1)
