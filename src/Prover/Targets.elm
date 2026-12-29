module Prover.Targets exposing (Targets(..), check, decode, items, map, parse, request, sequence, version)

{-| Dispatch the same verification over one interpretation or both runtime
targets. A multi-target bundle shares source and keeps independent traces.
Only a complete, versioned set of traces can supply the replay defaults.
-}

import Json.Decode as D exposing (Decoder)
import Prover.Numeric as Num exposing (Target(..))


type Targets a
    = Single Target a
    | Both a a


parse : String -> Result String (Targets ())
parse name =
    case name of
        "exact" ->
            Ok (Single Exact ())

        "js" ->
            Ok (Single JavaScript ())

        "eco-native" ->
            Ok (Single EcoNative ())

        "all" ->
            Ok (Both () ())

        -- fallback-ok: Never reinterpret unknown targets.
        _ ->
            Err "Expected --target=exact, js, eco-native or all"


check : Maybe (Targets ()) -> Targets ()
check requested =
    -- fallback-ok: Existing projects prove mathematical identities by default.
    Maybe.withDefault (Single Exact ()) requested


map : (Target -> a -> b) -> Targets a -> Targets b
map f targets =
    case targets of
        Single target x ->
            Single target (f target x)

        Both js native ->
            Both (f JavaScript js) (f EcoNative native)


items : Targets a -> List a
items targets =
    case targets of
        Single _ x ->
            [ x ]

        Both js native ->
            [ js, native ]


sequence : Targets (Result e a) -> Result e (Targets a)
sequence targets =
    case targets of
        Single target x ->
            Result.map (Single target) x

        Both js native ->
            Result.map2 Both js native


request : Decoder (Maybe (Targets ()))
request =
    D.keyValuePairs D.value
        |> D.andThen
            (\fields ->
                if List.any (Tuple.first >> (==) "target") fields then
                    D.field "target" D.string
                        |> D.andThen
                            (\s ->
                                case parse s of
                                    Ok target ->
                                        D.succeed (Just target)

                                    Err message ->
                                        D.fail message
                            )

                else
                    D.succeed Nothing
            )


version : Targets a -> String
version =
    map (\t _ -> Num.identityOf t) >> items >> String.join "+"


{-| An explicit cross-target request tries the supplied trace under the
requested semantics. No theorem, context or earlier verdict is imported.
-}
select : Maybe (Targets ()) -> Targets a -> Targets a
select requested stored =
    case requested of
        Nothing ->
            stored

        Just selected ->
            map
                (\target () ->
                    case stored of
                        Single _ entries ->
                            entries

                        Both js native ->
                            if target == EcoNative then
                                native

                            else
                                js
                )
                selected


decode : Maybe (Targets ()) -> Decoder a -> Decoder (Targets a)
decode requested entries =
    let
        trace =
            D.map2 Tuple.pair (D.field "target" D.string) (D.field "certificates" entries)

        recorded id traces =
            let
                checked sets =
                    if id == version sets then
                        D.succeed sets

                    else
                        D.fail "Unsupported or incomplete numeric interpretation"
            in
            case traces of
                [ ( "js", js ) ] ->
                    checked (Single JavaScript js)

                [ ( "eco-native", native ) ] ->
                    checked (Single EcoNative native)

                [ ( "js", js ), ( "eco-native", native ) ] ->
                    checked (Both js native)

                -- fallback-ok: A runtime bundle has exactly one trace per selected target.
                _ ->
                    D.fail "Invalid target certificates"

        bundle fields =
            let
                has name =
                    List.any (Tuple.first >> (==) name) fields
            in
            if has "interpretation" || has "targets" then
                if has "certificates" then
                    D.fail "Mixed legacy and target certificates"

                else
                    D.map2 recorded (D.field "interpretation" D.string) (D.field "targets" (D.list trace)) |> D.andThen identity

            else
                D.map (Single Exact) (D.field "certificates" entries)
    in
    D.keyValuePairs D.value |> D.andThen bundle |> D.map (select requested)
