module Prover.Input exposing (bundle, printable, problem, recursive, utf8)

{-| The file port transports one Latin-1 code unit per byte. Unicode and
the spelling of JSON numbers are checked before conversion can lose them.
-}

import Json.Decode as Decode
import Prover.Elm as Elm


{-| Bound every recursive decoder, including workers receiving a value
directly. Flat lists and certificate node counts do not consume depth.
-}
recursive : (Decode.Decoder a -> Decode.Decoder a) -> Decode.Decoder a
recursive layer =
    let
        descend left =
            if left <= 0 then
                Decode.fail "Certificate exceeds nesting budget"

            else
                Decode.lazy (\() -> layer (descend (left - 1)))
    in
    descend 512


{-| Never stringify an untrusted subtree to report a decoder failure.
It may still contain thousands of nested nodes beyond the depth limit.
-}
problem : Decode.Error -> String
problem error =
    let
        describe path cause =
            case cause of
                Decode.Field field inner ->
                    describe (("." ++ field) :: path) inner

                Decode.Index index inner ->
                    describe (("[" ++ String.fromInt index ++ "]") :: path) inner

                Decode.OneOf errors ->
                    String.join " or " (List.map (describe path) errors)

                Decode.Failure message _ ->
                    String.concat (List.reverse path) ++ " " ++ message
    in
    describe [] error


type Utf8
    = Plain Int Int (List String)
    | Sequence Int Int Int Int (List String)
    | Malformed


utf8 : String -> Result String String
utf8 bytes =
    let
        consume ch state =
            let
                b =
                    Char.toCode ch
            in
            case state of
                Plain start i rev ->
                    let
                        begin length minimum lead =
                            Sequence (i + 1) length minimum lead (String.slice start i bytes :: rev)
                    in
                    if b < 128 then
                        Plain start (i + 1) rev

                    else if b >= 0xC2 && b <= 0xDF then
                        begin 1 128 (b - 0xC0)

                    else if b >= 0xE0 && b <= 0xEF then
                        begin 2 0x0800 (b - 0xE0)

                    else if b >= 0xF0 && b <= 0xF4 then
                        begin 3 0x00010000 (b - 0xF0)

                    else
                        Malformed

                Sequence i left minimum acc rev ->
                    let
                        code =
                            acc * 64 + b - 128
                    in
                    if b < 128 || b > 191 then
                        Malformed

                    else if left > 1 then
                        Sequence (i + 1) (left - 1) minimum code rev

                    else if code < minimum || code > 0x0010FFFF || surrogate code then
                        Malformed

                    else
                        Plain (i + 1) (i + 1) (String.fromChar (Char.fromCode code) :: rev)

                Malformed ->
                    Malformed
    in
    if String.all (\c -> Char.toCode c < 128) bytes then
        Ok bytes

    else
        case String.foldl consume (Plain 0 0 []) bytes of
            Plain start _ rev ->
                let
                    decoded =
                        String.concat (List.reverse (String.dropLeft start bytes :: rev))
                in
                if String.startsWith "\u{FEFF}" decoded then
                    Ok (String.dropLeft 1 decoded)

                else
                    Ok decoded

            -- fallback-ok: Incomplete final sequences and malformed bytes both fail.
            _ ->
                Err "The encoded data was not valid for encoding utf-8"


surrogate : Int -> Bool
surrogate code =
    code >= 0xD800 && code <= 0xDFFF


type Token
    = Outside
    | Integer Int
    | Quoted
    | Escaped
    | HexDigits Bool Int Int
    | High
    | LowEscape
    | Invalid String


scalarError : Token
scalarError =
    Invalid "Certificate strings must contain Unicode scalar values"


bundle : Decode.Decoder a -> String -> Result String a
bundle decoder text =
    let
        integerError =
            Invalid "Certificate numbers must be safe integer literals"

        outside c =
            if c == '"' then
                Quoted

            else if Char.isDigit c then
                Integer (Char.toCode c - 48)

            else
                Outside

        hex pair length n c =
            let
                digit =
                    if Char.isDigit c then
                        Char.toCode c - 48

                    else
                        Char.toCode (Char.toLower c) - 87

                code =
                    n * 16 + digit
            in
            if not (Char.isHexDigit c) then
                Invalid "Malformed JSON Unicode escape"

            else if length < 3 then
                HexDigits pair (length + 1) code

            else if code >= 0xDC00 && code <= 0xDFFF then
                if pair then
                    Quoted

                else
                    scalarError

            else if pair then
                scalarError

            else if surrogate code then
                High

            else
                Quoted

        scan c token =
            case token of
                Outside ->
                    outside c

                Integer n ->
                    if Char.isDigit c then
                        let
                            next =
                                n * 10 + (Char.toCode c - 48)
                        in
                        if Elm.isSafeInt next then
                            Integer next

                        else
                            integerError

                    else if c == '.' || c == 'e' || c == 'E' then
                        integerError

                    else
                        outside c

                Quoted ->
                    if c == '\\' then
                        Escaped

                    else if c == '"' then
                        Outside

                    else
                        Quoted

                Escaped ->
                    if c == 'u' then
                        HexDigits False 0 0

                    else
                        Quoted

                HexDigits pair length n ->
                    hex pair length n c

                High ->
                    if c == '\\' then
                        LowEscape

                    else
                        scalarError

                LowEscape ->
                    if c == 'u' then
                        HexDigits True 0 0

                    else
                        scalarError

                Invalid _ ->
                    token
    in
    if not (Elm.validString text) then
        Err "Certificate strings must contain Unicode scalar values"

    else
        case String.foldl scan Outside text of
            Invalid reason ->
                Err reason

            -- fallback-ok: The JSON decoder checks the complete grammar and certificate layout.
            _ ->
                Decode.decodeString decoder text
                    |> Result.mapError (\err -> "Invalid certificate JSON: " ++ problem err)


{-| Terminal output cannot contain Unicode control characters, format
controls, line separators or paragraph separators supplied by a file.
-}
printable : String -> String
printable text =
    let
        control code =
            let
                between low high =
                    code >= low && code <= high
            in
            code
                < 32
                || between 127 159
                || List.member code [ 0xAD, 0x061C, 0x06DD, 0x070F, 0x08E2, 0x180E, 0xFEFF, 0x000110BD, 0x000110CD, 0x000E0001 ]
                || between 0x0600 0x0605
                || between 0x0890 0x0891
                || between 0x200B 0x200F
                || between 0x2028 0x202E
                || between 0x2060 0x2064
                || between 0x2066 0x206F
                || between 0xFFF9 0xFFFB
                || between 0x00013430 0x0001343F
                || between 0x0001BCA0 0x0001BCA3
                || between 0x0001D173 0x0001D17A
                || between 0x000E0020 0x000E007F

        hex n =
            let
                i =
                    modBy 16 n

                digit =
                    String.slice i (i + 1) "0123456789abcdef"
            in
            if n < 16 then
                digit

            else
                hex (n // 16) ++ digit

        escape ch =
            let
                code =
                    Char.toCode ch
            in
            if control code then
                "\\u{" ++ hex code ++ "}"

            else
                String.fromChar ch
    in
    String.concat (List.map escape (String.toList text))
