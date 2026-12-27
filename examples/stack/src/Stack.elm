module Stack exposing
    ( Stack(..)
    , append
    , empty
    , peek
    , pop
    , push
    , size
    )


type Stack a
    = Empty
    | Push a (Stack a)


empty : Stack a
empty =
    Empty


push : a -> Stack a -> Stack a
push x s =
    Push x s


pop : Stack a -> Maybe ( a, Stack a )
pop s =
    case s of
        Empty ->
            Nothing

        Push x rest ->
            Just ( x, rest )


peek : Stack a -> Maybe a
peek s =
    case s of
        Empty ->
            Nothing

        Push x _ ->
            Just x


append : Stack a -> Stack a -> Stack a
append a b =
    case a of
        Empty ->
            b

        Push x rest ->
            Push x (append rest b)


size : Stack a -> Int
size s =
    case s of
        Empty ->
            0

        Push _ rest ->
            1 + size rest
