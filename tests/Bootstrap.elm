module Bootstrap exposing (run)

import Edits
import Elm.Syntax.Module as Module
import Elm.Syntax.Node as Node
import IO exposing (Context, Task(..), andThen)
import Json.Encode as E
import Projects
import Scenario as S exposing (Source)
import Syntax


checker : String
checker =
    "src/Prover/Check.elm"


sources : List String
sources =
    [ "src/Prover/Graph.elm"
    , "src/Prover/Int64.elm"
    , "src/Prover/Numeric.elm"
    , "src/Prover/Elm.elm"
    , "src/Prover/Coverage.elm"
    , "src/Prover/Sites.elm"
    , "src/Prover/Typing.elm"
    , "src/Prover/Spec.elm"
    , checker
    , "proofs/ElmProof.elm"
    , "proofs/CheckProof.elm"
    ]


type alias Change =
    { theorem : String, owner : String, edit : ( String, String ) }


changes : List Change
changes =
    [ Change "reduceZero" "reduce" ( "    in\n    end", "    in\n    EInt 0" )
    , Change "acceptDefinition" "accept" ( "if cert.goal /= goal then\n        False", "if cert.goal /= goal then\n        True" )
    , Change "checkNodeSound" "checkNode" ( "checkNode prog table node =\n    replayNode prog table node", "checkNode prog table node =\n    Nothing" )
    , Change "expandSym" "expandUsing" ( "single baseIdx RSym [ si ]", "single baseIdx RTrueIntro []" )
    , Change "expandCompute" "expandUsing" ( "Elm.validFuel fuelL && Elm.validFuel fuelR", "Elm.validFuel fuelR" )
    , Change "expandCompute" "expandUsing" ( "Elm.validFuel fuelL && Elm.validFuel fuelR", "Elm.validFuel fuelL" )
    , Change "factsOfIdentity" "factsOf" ( "factsOf thms =\n    thms", "factsOf thms =\n    Array.empty" )
    , Change "expandFoldSound" "expandFold" ( "expandFold prog rest (expandStep prog node state)", "expandFold prog rest state" )
    , Change "transitionSound" "expandStep" ( "indices = Array.push resultIdx trace.indices", "indices = trace.indices" )
    , Change "computeSound" "computeExpansion" ( "( RTrans, [ lIdx, symIdx ] )", "( RTrans, [ lIdx, lIdx ] )" )
    , Change "replayNodeSound" "replayNode" ( "Spec.replayStepsLoop prog added table Nothing", "Nothing" )
    , Change "traceSound" "expandNodesLoop" ( "List.reverse trace.reversed", "trace.reversed" )
    ]


replaceChecker : String -> List Source -> List Source
replaceChecker content =
    List.map
        (\f ->
            if f.path == checker then
                { f | content = content }

            else
                f
        )


mutate : Context -> List Source -> Source -> Task ()
mutate ctx files source =
    let
        apply file change =
            let
                request content =
                    S.request ctx "self-check" [ ( "files", S.encodeFiles (replaceChecker content files) ) ]

                refuted report =
                    IO.check ("Expected refutation of " ++ change.theorem ++ "\n" ++ S.details report)
                        (not report.ok && List.any (\r -> r.name == change.theorem && not r.passed) report.results)
            in
            Syntax.top change.owner file
                |> Result.andThen (\fn -> Edits.within source.content fn.declaration change.edit)
                |> IO.fromResult
                |> andThen request
                |> andThen refuted
                |> IO.label change.theorem
    in
    Syntax.parse checker source.content |> IO.fromResult |> andThen (\file -> IO.each (apply file) changes)


weaken : Source -> Task ( List String, Source )
weaken source =
    let
        replace file =
            let
                prefix =
                    String.join "." (Module.moduleName (Node.value file.moduleDefinition)) ++ "."

                functions =
                    List.map (.declaration >> Node.value) (Syntax.functions file)

                names =
                    List.map (\fn -> prefix ++ Node.value fn.name) functions

                edits =
                    List.map (\fn -> ( Node.range fn.expression, "claim Proof.true refl" )) functions
            in
            Edits.replace source.content edits |> IO.fromResult |> IO.map (\text -> ( names, { source | content = text } ))
    in
    if String.startsWith "proofs/" source.path then
        Syntax.parse source.path source.content |> IO.fromResult |> andThen replace

    else
        Done ( [], source )


polymorphic : Source -> Task String
polymorphic source =
    let
        change fn =
            case fn.signature of
                Just annotation ->
                    Edits.replace source.content
                        [ ( Node.range (Node.value annotation).typeAnnotation, "a -> b -> c -> Bool" )
                        , ( Node.range (Node.value fn.declaration).expression, "True" )
                        ]

                Nothing ->
                    Err "Missing checker signature"
    in
    Syntax.parse checker source.content |> Result.andThen (Syntax.top "accept") |> Result.andThen change |> IO.fromResult


pins : Context -> List Source -> Source -> Task ()
pins ctx files source =
    let
        pinned showSteps names expected report =
            IO.check ("Expected only the bootstrap pin failures.\n" ++ S.details report)
                (not report.ok
                    && List.sort report.errors
                    == List.sort expected
                    && List.sort (List.map S.fullName report.results)
                    == List.sort names
                    && List.all (\row -> row.passed && row.nodeCount > 0 && (not showSteps || S.verified row)) report.results
                )

        exercise pairs =
            let
                weakened =
                    List.map Tuple.second pairs

                names =
                    List.concatMap Tuple.first pairs

                expected =
                    List.map ((++) "Self-check requires the exact Spec-verified statement ") names

                replay rows supplied spec errors =
                    S.request ctx "replay" (( "requireSpec", E.bool spec ) :: S.payload (S.bundle supplied rows))
                        |> andThen (pinned spec names errors)

                verify report =
                    IO.all
                        [ pinned True names expected report
                        , replay report.results weakened False expected
                        , polymorphic source
                            |> andThen
                                (\content ->
                                    replay report.results
                                        (replaceChecker content weakened)
                                        True
                                        ("Self-check requires the exact signature of Prover.Check.accept" :: expected)
                                )
                        ]
            in
            IO.check "Incomplete bootstrap inventory" (List.length names == 82)
                |> andThen (\_ -> S.request ctx "self-check" [ ( "files", S.encodeFiles weakened ), ( "includeCertificates", E.bool True ) ])
                |> andThen verify
    in
    IO.collect weaken files |> andThen exercise


run : Context -> Task ()
run ctx =
    let
        ordinary =
            [ S.source "Prover.Check" "accept = True"
            , S.source "CheckProof" """import Prover.Check
import Proof exposing (..)
ok = claim (equal Prover.Check.accept True) refl"""
            ]

        namesake =
            [ S.source "CheckProof" "import Proof\nacceptSound = Proof.trivial" ]

        test files =
            case List.filter (\f -> f.path == checker) files of
                [ source ] ->
                    IO.all
                        [ S.roundTrip ctx ordinary |> IO.map (always ())
                        , S.roundTrip ctx namesake |> IO.map (always ())
                        , S.request ctx "self-check" [ ( "files", S.encodeFiles namesake ) ]
                            |> andThen (\r -> IO.check "Explicit self-check lost its pins" (not r.ok && List.length r.errors == 83))
                        , mutate ctx files source
                        , pins ctx files source
                        , IO.log "Bootstrap checks passed for all 82 statement pins, checker signature and 12 implementation mutations."
                        ]

                _ ->
                    Failed "Missing checker source"
    in
    Projects.sources ctx sources |> andThen test
