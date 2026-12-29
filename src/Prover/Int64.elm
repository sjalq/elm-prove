module Prover.Int64 exposing
    ( Int64
    , add
    , divide
    , fromSafe
    , modulus
    , multiply
    , negative
    , opposite
    , order
    , safe
    , safeMax
    , subtract
    , toSafe
    , toString
    , zero
    )

{-| A signed two's complement word. From most to least significant, the
three limbs have 20, 22 and 22 bits. Even the largest multiplication
column (three products and a carry) fits exactly in a JS Number. Every
host quotient below fits a signed 32-bit Int.
-}


type Int64
    = Word Int Int Int


base : Int
base =
    4194304


top : Int
top =
    1048576


zero : Int64
zero =
    Word 0 0 0


one : Int64
one =
    Word 0 0 1


safeMax : Int
safeMax =
    9007199254740991


safe : Int -> Bool
safe n =
    -safeMax <= n && n <= safeMax


fromSafe : Int -> Maybe Int64
fromSafe n =
    if safe n then
        let
            x =
                abs n

            upper =
                x // base
        in
        Just (signed (n < 0) (Word (modBy top (upper // base)) (modBy base upper) (modBy base x)))

    else
        Nothing


toSafe : Int64 -> Maybe Int
toSafe value =
    case magnitude value of
        Word high mid low ->
            if high < 512 then
                let
                    n =
                        (high * base + mid) * base + low
                in
                if negative value then
                    Just -n

                else
                    Just n

            else
                Nothing


negative : Int64 -> Bool
negative (Word high _ _) =
    high >= 524288


signed : Bool -> Int64 -> Int64
signed sign n =
    if sign then
        opposite n

    else
        n


magnitude : Int64 -> Int64
magnitude n =
    signed (negative n) n


{-| Carry nonnegative columns. Discard bits above the sign bit.
-}
word : Int -> Int -> Int -> Int64
word high mid low =
    let
        middle =
            mid + low // base
    in
    Word (modBy top (high + middle // base)) (modBy base middle) (modBy base low)


add : Int64 -> Int64 -> Int64
add (Word a b c) (Word x y z) =
    word (a + x) (b + y) (c + z)


opposite : Int64 -> Int64
opposite (Word a b c) =
    word (top - 1 - a) (base - 1 - b) (base - c)


subtract : Int64 -> Int64 -> Int64
subtract x y =
    add x (opposite y)


multiply : Int64 -> Int64 -> Int64
multiply (Word a b c) (Word x y z) =
    word (a * z + b * y + c * x) (b * z + c * y) (c * z)


unsigned : Int64 -> Int64 -> Order
unsigned (Word a b c) (Word x y z) =
    compare ( a, b, c ) ( x, y, z )


order : Int64 -> Int64 -> Order
order a b =
    if negative a == negative b then
        unsigned a b

    else if negative a then
        LT

    else
        GT


{-| Unsigned long division of magnitudes, including the magnitude of
the minimum signed value. A remainder is always less than the divisor,
so bringing down one more bit cannot overflow.
-}
quotRem : Int64 -> Int64 -> ( Int64, Int64 )
quotRem x y =
    let
        divisor =
            magnitude y

        negX =
            negative x

        negQ =
            negX /= negative y

        walk bits input q r =
            if bits == 0 then
                ( signed negQ q, signed negX r )

            else
                let
                    next =
                        add input input

                    more =
                        add q q

                    brought =
                        if negative input then
                            add (add r r) one

                        else
                            add r r
                in
                if unsigned brought divisor /= LT then
                    walk (bits - 1) next (add more one) (subtract brought divisor)

                else
                    walk (bits - 1) next more brought
    in
    if divisor == zero then
        ( zero, zero )

    else
        walk 64 (magnitude x) zero zero


divide : Int64 -> Int64 -> Int64
divide x y =
    Tuple.first (quotRem x y)


modulus : Int64 -> Int64 -> Int64
modulus m x =
    let
        r =
            Tuple.second (quotRem x m)
    in
    if r /= zero && negative r /= negative m then
        add r m

    else
        r


toString : Int64 -> String
toString n =
    let
        digits (Word a b c) suffix =
            let
                mid =
                    modBy 10 a * base + b

                low =
                    modBy 10 mid * base + c

                rest =
                    Word (a // 10) (mid // 10) (low // 10)

                result =
                    String.fromInt (modBy 10 low) ++ suffix
            in
            if rest == zero then
                result

            else
                digits rest result
    in
    if negative n then
        "-" ++ digits (opposite n) ""

    else
        digits n ""
