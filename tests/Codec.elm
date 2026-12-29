port module Codec exposing (main)

{-| Export the same positive judgments as the branch tests, including
intermediate judgments that cannot be final project goals.
-}

import Json.Decode as Decode
import Json.Encode as Encode
import KernelCases
import Prover.Check exposing (CertNode(..), Certificate)
import Prover.Elm exposing (Expr(..))
import Prover.Main as Main
import Prover.Spec exposing (Formula(..), IntAxiom(..))


port done : Encode.Value -> Cmd msg


main : Program () () ()
main =
    let
        -- Reachability is an intermediate judgment, never an input goal.
        positive _ expected nodes =
            case expected of
                Nothing ->
                    Nothing

                Just ( _, FReach _ _ ) ->
                    Just (Certificate FTrue (nodes ++ [ NTrueIntro ]))

                Just ( _, goal ) ->
                    Just (Certificate goal nodes)

        encode certificate =
            let
                json =
                    Main.encodeCertificate certificate
            in
            if Decode.decodeValue Main.decodeCertificate json == Ok certificate then
                json

            else
                Encode.null

        zero =
            EInt 0

        axioms =
            [ AxAddZeroRight zero
            , AxAddZeroLeft zero
            , AxAddComm zero zero
            , AxAddAssoc zero zero zero
            , AxSubSelf zero
            , AxSubAdd zero zero
            , AxAddSub zero zero
            , AxLeRefl zero
            , AxLeTrans zero zero zero
            , AxLeAntisym zero zero
            , AxLeAddMono zero zero zero
            , AxLeAddCancel zero zero zero
            , AxLtToLeSucc zero zero
            , AxLeSuccToLt zero zero
            , AxLtToLe zero zero
            , AxNotLeToGt zero zero
            , AxNotLtToLe zero zero
            , AxGtToLt zero zero
            , AxGeToLe zero zero
            , AxEqBoolTrue zero zero
            , AxEqBoolFalse zero zero
            , AxEqBoolRefl zero
            , AxNotBool (EBool True)
            ]

        certificates =
            Certificate FTrue (List.map NIntAxiom axioms ++ [ NTrueIntro ])
                :: List.filterMap identity (KernelCases.cases positive)
    in
    Platform.worker
        { init = \() -> ( (), done (Encode.list encode certificates) )
        , update = \_ model -> ( model, Cmd.none )
        , subscriptions = \_ -> Sub.none
        }
