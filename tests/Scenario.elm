module Scenario exposing
    ( Bundle
    , Entry
    , Report
    , Row
    , Source
    , bundle
    , bundleDecoder
    , check
    , details
    , encode
    , encodeFiles
    , expectRows
    , expectRowsWith
    , expectSourceError
    , exposed
    , find
    , fullName
    , metadata
    , ordered
    , payload
    , proof
    , proofWith
    , replay
    , reportDecoder
    , request
    , roundTrip
    , source
    , verified
    , write
    )

{-| Independent consumer of the public worker protocol. Keep the raw
certificates intact until a particular corruption is requested.
-}

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E


type alias Source =
    { path : String, content : String }


type alias Entry =
    { name : String, certificate : E.Value }


type alias Bundle =
    { files : List Source, certificates : List Entry }


type alias Report =
    { ok : Bool, results : List Row, errors : List String, nonTotalFunctions : List String }


type alias Row =
    { name : String
    , moduleName : String
    , kind : String
    , passed : Bool
    , specVerified : Bool
    , nodeCount : Int
    , specStepCount : Int
    , message : String
    , goal : String
    , certificate : Maybe E.Value
    }


reportDecoder : D.Decoder Report
reportDecoder =
    let
        row =
            D.map8 Row
                (D.field "name" D.string)
                (D.field "moduleName" D.string)
                (D.field "kind" D.string)
                (D.field "passed" D.bool)
                (D.field "specVerified" D.bool)
                (D.field "nodeCount" D.int)
                (D.field "specStepCount" D.int)
                (D.field "message" D.string)
                |> D.andThen (\build -> D.map2 build (D.field "goal" D.string) (D.maybe (D.field "certificate" D.value)))
    in
    D.map4 Report
        (D.field "ok" D.bool)
        (D.field "results" (D.list row))
        (D.field "errors" (D.list D.string))
        (D.oneOf [ D.field "nonTotalFunctions" (D.list D.string), D.succeed [] ])


source : String -> String -> Source
source name body =
    exposed name ".." body


exposed : String -> String -> String -> Source
exposed name exports body =
    Source (String.replace "." "/" name ++ ".elm") ("module " ++ name ++ " exposing (" ++ exports ++ ")\n" ++ body ++ "\n")


proof : String -> Source
proof =
    proofWith ""


proofWith : String -> String -> Source
proofWith imports body =
    source "Proofs"
        ("import Proof exposing (Proof, assume, auto, byCases, claim, compute, equal, evaluates, impossible, induct, inject, natInduct, omega, refl, requires, rewrite, simp, terminatesBy, todo, trivial, use, when)\n"
            ++ imports
            ++ "\n\n"
            ++ body
        )


write : String -> List Source -> Task ()
write dir =
    IO.each (\file -> IO.write (dir ++ "/" ++ file.path) file.content)


fullName : Row -> String
fullName row =
    row.moduleName ++ "." ++ row.name


metadata : List Row -> List ( String, Int, Int )
metadata =
    List.map (\row -> ( fullName row, row.nodeCount, row.specStepCount ))


details : Report -> String
details report =
    String.join "\n"
        (report.errors
            ++ List.filterMap
                (\r ->
                    if r.passed then
                        Nothing

                    else
                        Just (fullName r ++ " " ++ r.message)
                )
                report.results
        )


bundle : List Source -> List Row -> Bundle
bundle files rows =
    Bundle files (List.filterMap (\row -> Maybe.map (Entry (fullName row)) row.certificate) rows)


bundleDecoder : D.Decoder Bundle
bundleDecoder =
    D.map2 Bundle
        (D.field "files" (D.list (D.map2 Source (D.field "path" D.string) (D.field "content" D.string))))
        (D.field "certificates" (D.list (D.map2 Entry (D.field "name" D.string) (D.field "certificate" D.value))))


encodeFiles : List Source -> E.Value
encodeFiles =
    E.list (\file -> E.object [ ( "path", E.string file.path ), ( "content", E.string file.content ) ])


payload : Bundle -> List ( String, E.Value )
payload data =
    [ ( "files", encodeFiles data.files )
    , ( "certificates", E.list (\e -> E.object [ ( "name", E.string e.name ), ( "certificate", e.certificate ) ]) data.certificates )
    ]


encode : Bundle -> E.Value
encode =
    payload >> E.object


request : Context -> String -> List ( String, E.Value ) -> Task Report
request ctx command fields =
    IO.worker ctx (E.object (( "command", E.string command ) :: ( "requireSpec", E.bool True ) :: fields)) reportDecoder


check : Context -> List Source -> Task Report
check ctx files =
    request ctx "check" [ ( "files", encodeFiles files ), ( "includeCertificates", E.bool True ) ]


replay : Context -> Bundle -> Task Report
replay ctx data =
    request ctx "replay" (payload data)


verified : Row -> Bool
verified row =
    row.passed && row.specVerified && row.specStepCount > 0


roundTrip : Context -> List Source -> Task (List Row)
roundTrip ctx files =
    let
        evidence generating row =
            if row.kind == "registration" then
                row.passed && not row.specVerified && row.specStepCount == 0 && row.nodeCount == 0 && row.certificate == Nothing

            else
                verified row && row.nodeCount > 0 && (not generating || row.certificate /= Nothing)

        valid generating report =
            report.ok && List.isEmpty report.errors && List.all (evidence generating) report.results

        verify original =
            let
                data =
                    bundle files original.results

                compare actual =
                    if valid False actual && metadata actual.results == metadata original.results && List.map .kind actual.results == List.map .kind original.results then
                        Done original.results

                    else
                        Failed ("Source-bound replay disagreed with verification.\n" ++ details actual)
            in
            if valid True original && not (List.isEmpty data.certificates) then
                E.encode 0 (encode data) |> IO.json bundleDecoder |> andThen (replay ctx) |> andThen compare

            else
                Failed ("Expected at least one verified certificate.\n" ++ details original)
    in
    check ctx files |> andThen verify


expectRows : List String -> List String -> Report -> Task ()
expectRows =
    expectRowsWith verified


expectRowsWith : (Row -> Bool) -> List String -> List String -> Report -> Task ()
expectRowsWith checked good bad report =
    let
        names flag =
            List.filter (\row -> row.passed == flag) report.results |> List.map .name |> List.sort

        evidence row =
            if row.passed then
                row.kind == "registration" || checked row

            else
                row.message /= ""
    in
    if
        List.isEmpty report.errors
            && report.ok
            == List.isEmpty bad
            && names True
            == List.sort good
            && names False
            == List.sort bad
            && List.all evidence report.results
    then
        Done ()

    else
        Failed ("Unexpected verification rows. Passed " ++ String.join ", " (names True) ++ "\n" ++ details report)


expectSourceError : Context -> List String -> List Source -> Task ()
expectSourceError ctx fragments files =
    let
        verify report =
            let
                message =
                    String.toLower (String.join "\n" report.errors)
            in
            IO.check ("Expected source error containing " ++ String.join ", " fragments ++ ". " ++ details report)
                (not report.ok
                    && not (List.isEmpty report.errors)
                    && not (List.any .passed report.results)
                    && List.any (\part -> ordered (String.split ".*" (String.toLower part)) message) fragments
                )
    in
    check ctx files |> andThen verify


find : String -> List Row -> Task Row
find name rows =
    case List.filter (\r -> r.name == name) rows of
        [ row ] ->
            Done row

        _ ->
            Failed ("Expected exactly one row named " ++ name)


ordered : List String -> String -> Bool
ordered parts message =
    case parts of
        [] ->
            True

        first :: rest ->
            case String.indexes first message of
                at :: _ ->
                    ordered rest (String.dropLeft (at + String.length first) message)

                [] ->
                    False
