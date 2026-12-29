module NumericTest exposing (suite)

import Expect
import Fuzz
import Json.Decode as D
import KernelCases exposing (agreement)
import Prover.Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Expr(..), PrimOp(..))
import Prover.Int64 as I
import Prover.Main as Main
import Prover.Numeric as Num exposing (Target(..))
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Rule(..))
import Prover.Typing as Typing
import Test exposing (Test, describe, fuzz2, test)


suite : Test
suite =
    let
        seed =
            Fuzz.intRange -1000000000 1000000000

        large n =
            Maybe.map2 I.multiply (I.fromSafe n) (I.fromSafe I.safeMax)

        numeric n =
            case I.toSafe n of
                Just small ->
                    EInt small

                Nothing ->
                    EWide n

        native =
            Elm.preludeFor EcoNative

        js =
            Elm.preludeFor JavaScript

        decode s =
            D.decodeString Main.decodeCertificate
                ("{\"goal\":{\"tag\":\"FTrue\"},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EWide\",\"n\":\"" ++ s ++ "\"}}]}")

        x =
            EVar "x"

        binder =
            Elm.Binder "x" Typing.int

        cancel v =
            EPrim PSub [ EPrim PAdd [ v, EInt 2 ], EInt 2 ]

        law v =
            FForAll binder (FEq (cancel v) v)

        check ok prog v =
            agreement ok prog (law v) [ NIntAxiom (AxAddSub v (EInt 2)), NForAllIntro binder 0 ]
    in
    describe "Numeric interpretations"
        [ test "The same axiom has independent bounds at acceptance, incremental checking and replay" <|
            \_ ->
                Expect.all
                    [ \_ -> check True Elm.preludeProgram x
                    , \_ -> check True native x
                    , \_ -> check False js x
                    , \_ -> check True js (EPrim PIntDiv [ x, EInt 1 ])
                    , \_ -> check False js (EPrim PIntDiv [ EPrim PAdd [ x, EInt 1 ], EInt 1 ])
                    , \_ -> check False js (EPrim PSub [ EPrim PMul [ x, x ], EPrim PMul [ x, x ] ])
                    ]
                    ()
        , test "Independent numeric choices in data share a linear inspection budget" <|
            \_ ->
                let
                    choice i =
                        EIf (EVar ("b" ++ String.fromInt i)) (EPrim PAdd [ EInt i, EInt 2 ]) (EInt 0)

                    values =
                        List.map choice (List.range 1 24)

                    fields =
                        ERecord (List.indexedMap (\i value -> ( "a" ++ String.fromInt i, value )) values)

                    list =
                        Elm.listFrom values (ECtor "[]" [])

                    unsafeTail =
                        Elm.listFrom values (EApp (ELam "unused" (ECtor "[]" [])) (EPrim PAdd [ x, EInt 2 ]))
                in
                Expect.equal ( True, True, False )
                    ( Elm.safeArithmetic js fields, Elm.safeArithmetic js list, Elm.safeArithmetic js unsafeTail )
        , test "An opaque theorem cannot be used as a premise in another interpretation" <|
            \_ ->
                case ( Spec.prepare native, Spec.prepare js ) of
                    ( Ok a, Ok b ) ->
                        case Spec.step a RTrueIntro [] of
                            Just fact ->
                                Expect.equal ( True, False ) ( Spec.step a RAndIntro [ fact, fact ] /= Nothing, Spec.step b RAndIntro [ fact, fact ] /= Nothing )

                            Nothing ->
                                Expect.fail "Missing truth introduction"

                    _ ->
                        Expect.fail "Invalid core program"
        , test "Canonical wide JSON values are usable only on native" <|
            \_ ->
                case ( decode "-9223372036854775808", decode "9223372036854775807" ) of
                    ( Ok low, Ok high ) ->
                        case ( low.nodes, high.nodes ) of
                            ( [ NRefl lo ], [ NRefl hi ] ) ->
                                Expect.all
                                    [ \_ -> agreement True native (FEq lo lo) low.nodes
                                    , \_ -> agreement False js (FEq lo lo) low.nodes
                                    , \_ -> agreement False Elm.preludeProgram (FEq hi hi) high.nodes
                                    , \_ -> agreement False native (FEq (EWide I.zero) (EWide I.zero)) [ NRefl (EWide I.zero) ]
                                    , \_ -> agreement True native (FEq (EPrim PAdd [ hi, EInt 1 ]) lo) [ NCompute 1 0 (EPrim PAdd [ hi, EInt 1 ]) lo ]
                                    , \_ -> Expect.equal (Ok low) (D.decodeValue Main.decodeCertificate (Main.encodeCertificate low))
                                    , \_ -> Expect.equal (Ok high) (D.decodeValue Main.decodeCertificate (Main.encodeCertificate high))
                                    ]
                                    ()

                            _ ->
                                Expect.fail "Missing wide literals"

                    _ ->
                        Expect.fail "The native limits must be representable"
        , test "Reject decimal aliases, out-of-domain words and noncanonical small values" <|
            \_ ->
                [ "-9223372036854775809", "9223372036854775808", "18446744073709551615", "02", "0", "-0", "1", "9007199254740991", "009007199254740992", "9.3e16", "+9007199254740992", "900719925474099A" ]
                    |> List.filterMap (decode >> Result.toMaybe)
                    |> Expect.equal []
        , fuzz2 seed seed "Word arithmetic satisfies cancellation, signed division and modulus" <|
            \a b ->
                case ( large a, large b ) of
                    ( Just v, Just divisor ) ->
                        let
                            q =
                                I.divide v divisor

                            r =
                                I.modulus divisor v

                            signed =
                                I.subtract v (I.multiply q divisor)

                            correct =
                                if divisor == I.zero then
                                    q == I.zero && r == I.zero

                                else
                                    (r == I.zero || I.negative r == I.negative divisor)
                                        && (if I.negative divisor then
                                                I.order r divisor == GT

                                            else
                                                I.order r divisor == LT
                                           )
                                        && (signed == I.zero || I.negative signed == I.negative v)
                                        && (r == signed || r == I.add signed divisor)
                        in
                        Expect.equal ( v, v, True ) ( I.subtract (I.add v divisor) divisor, I.opposite (I.opposite v), correct )

                    _ ->
                        Expect.fail "Invalid word seeds"
        , fuzz2 seed seed "Wide generated facts retain their precise value in JSON and kernel reduction" <|
            \a b ->
                case ( large a, large b ) of
                    ( Just v, Just offset ) ->
                        let
                            sum =
                                EPrim PAdd [ numeric v, numeric offset ]

                            goal =
                                FEq sum (numeric (I.add v offset))

                            cert =
                                { goal = goal, nodes = [ NCompute 1 0 sum (numeric (I.add v offset)) ] }
                        in
                        case D.decodeValue Main.decodeCertificate (Main.encodeCertificate cert) of
                            Ok parsed ->
                                Expect.all [ \_ -> Expect.equal cert parsed, \_ -> agreement True native goal parsed.nodes ] ()

                            Err err ->
                                Expect.fail (D.errorToString err)

                    _ ->
                        Expect.fail "Invalid word seeds"
        ]
