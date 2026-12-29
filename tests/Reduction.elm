port module Reduction exposing (main)

{-| Compare the actual checker reducer on lowered source with stock Elm.
A stuck term is distinct from every runtime value, including zero and False.
-}

import Dict
import Json.Encode as Encode
import Prover.Check as Check
import Prover.Elm as Elm exposing (Expr(..))
import Prover.Lower exposing (SourceFile)
import Prover.Prove as Prove
import Prover.Spec as Spec


port done : Encode.Value -> Cmd msg


main : Program (List SourceFile) () ()
main =
    Platform.worker
        { init = \files -> ( (), done (evaluate files) )
        , update = \_ model -> ( model, Cmd.none )
        , subscriptions = \_ -> Sub.none
        }


evaluate : List SourceFile -> Encode.Value
evaluate files =
    case Prove.parseAndLower files of
        Err errors ->
            Encode.object [ ( "errors", Encode.list Encode.string errors ) ]

        Ok prog ->
            let
                value fn =
                    case Check.reduce 512 prog fn.body of
                        EBool b ->
                            Encode.bool b

                        EInt n ->
                            if n == 0 && 1 / toFloat n < 0 then
                                Encode.object [ ( "negativeZero", Encode.bool True ) ]

                            else
                                Encode.int n

                        EString s ->
                            Encode.string s

                        EChar ch ->
                            Encode.string (String.fromChar ch)

                        end ->
                            if Elm.isValue (Spec.program prog) end then
                                Encode.string "unexpected runtime value"

                            else if Elm.stepTotal (Spec.program prog) end == Nothing then
                                Encode.null

                            else
                                Encode.string "reduction ran out of fuel"
            in
            (Spec.program prog).funcs
                |> Dict.filter (\name _ -> String.startsWith "Subjects." name)
                |> Encode.dict identity value
