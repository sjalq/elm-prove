module StackProofs exposing
    ( appendAssoc
    , appendEmpty
    , peekPush
    , roundTrip
    , sizeAppend
    )

import Proof exposing (Proof, claim, equal, omega, refl, rewrite)
import Stack exposing (Stack(..))


roundTrip : a -> Stack a -> Proof
roundTrip x s =
    claim (equal (Stack.pop (Stack.push x s)) (Just ( x, s ))) refl


peekPush : a -> Stack a -> Proof
peekPush x s =
    claim (equal (Stack.peek (Stack.push x s)) (Just x)) refl


appendEmpty : Stack a -> Proof
appendEmpty s =
    case s of
        Empty ->
            claim (equal (Stack.append Empty Empty) Empty) refl

        Push x rest ->
            claim (equal (Stack.append (Push x rest) Empty) (Push x rest))
                (rewrite (appendEmpty rest) refl)


appendAssoc : Stack a -> Stack a -> Stack a -> Proof
appendAssoc a b c =
    case a of
        Empty ->
            claim (equal (Stack.append (Stack.append Empty b) c) (Stack.append Empty (Stack.append b c))) refl

        Push x rest ->
            claim
                (equal
                    (Stack.append (Stack.append (Push x rest) b) c)
                    (Stack.append (Push x rest) (Stack.append b c))
                )
                (rewrite (appendAssoc rest b c) refl)


sizeAppend : Stack a -> Stack a -> Proof
sizeAppend a b =
    case a of
        Empty ->
            claim (equal (Stack.size (Stack.append Empty b)) (Stack.size Empty + Stack.size b)) omega

        Push x rest ->
            claim (equal (Stack.size (Stack.append (Push x rest) b)) (Stack.size (Push x rest) + Stack.size b))
                (rewrite (sizeAppend rest b) omega)
