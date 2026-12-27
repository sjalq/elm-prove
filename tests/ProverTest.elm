module ProverTest exposing (suite)

import Array
import Expect
import Fuzz
import Json.Decode as JD
import Prover.Check as Check exposing (CertNode(..), Certificate)
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..), Program)
import Prover.Main as Main
import Prover.Prove as Prove
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Rule(..))
import Test exposing (Test, describe, fuzz, fuzz2, test)


suite : Test
suite =
    describe "elm-prove kernel, checker, and soundness suite"
        [ describe "Prover.Elm operational semantics & totality"
            [ test "short-circuit False && loop 0 steps to False in stepTotal" <|
                \_ ->
                    let
                        prog =
                            programWithLoop

                        expr =
                            EPrim PAnd [ EBool False, EApp (EVar "M.loop") (EInt 0) ]
                    in
                    Elm.stepTotal prog expr
                        |> Expect.equal (Just (EBool False))
            , test "CBV beta does NOT discard diverging argument (\\_ -> False) (loop 0)" <|
                \_ ->
                    let
                        prog =
                            programWithLoop

                        expr =
                            EApp (ELam "_" (EBool False)) (EApp (EVar "M.loop") (EInt 0))
                    in
                    Elm.stepTotal prog expr
                        |> Expect.equal Nothing
            , test "isTotalExpr rejects loop 0 and diverging lambda" <|
                \_ ->
                    let
                        prog =
                            programWithLoop
                    in
                    Expect.all
                        [ \_ -> Expect.equal False (Elm.isTotalExpr prog (EApp (EVar "M.loop") (EInt 0)))
                        , \_ -> Expect.equal False (Elm.isTotalExpr prog (ELam "_" (EApp (EVar "M.loop") (EInt 0))))
                        , \_ -> Expect.equal True (Elm.isTotalExpr prog (EPrim PAdd [ EInt 1, EInt 2 ]))
                        ]
                        ()
            , test "53-bit safe integer overflow stays stuck instead of overflowing" <|
                \_ ->
                    Elm.stepTotal Elm.preludeProgram (EPrim PAdd [ EInt Elm.safeMax, EInt 1 ])
                        |> Expect.equal Nothing
            , test "isStructurallyTerminating rejects endless loop and growing recursion" <|
                \_ ->
                    let
                        loopDecl =
                            { name = "M.loop"
                            , params = [ "x" ]
                            , body = EPrim PAdd [ EInt 1, EApp (EVar "M.loop") (EVar "x") ]
                            , isTotal = False
                            }

                        growDecl =
                            { name = "M.grow"
                            , params = [ "n" ]
                            , body = EApp (EVar "M.grow") (EPrim PAdd [ EVar "n", EInt 1 ])
                            , isTotal = False
                            }

                        p1 =
                            Elm.addFunc loopDecl Elm.preludeProgram

                        p2 =
                            Elm.addFunc growDecl Elm.preludeProgram
                    in
                    Expect.all
                        [ \_ -> Expect.equal False (Elm.isStructurallyTerminating p1 loopDecl)
                        , \_ -> Expect.equal False (Elm.isStructurallyTerminating p2 growDecl)
                        ]
                        ()
            , test "isStructurallyTerminating rejects mutual recursion cycle" <|
                \_ ->
                    let
                        ping =
                            { name = "M.ping", params = [ "n" ], body = EApp (EVar "M.pong") (EVar "n"), isTotal = False }

                        pong =
                            { name = "M.pong", params = [ "n" ], body = EApp (EVar "M.ping") (EVar "n"), isTotal = False }

                        prog =
                            Elm.preludeProgram |> Elm.addFunc ping |> Elm.addFunc pong
                    in
                    Expect.all
                        [ \_ -> Expect.equal False (Elm.isStructurallyTerminating prog ping)
                        , \_ -> Expect.equal False (Elm.isStructurallyTerminating prog pong)
                        ]
                        ()
            ]
        , describe "Prover.Spec LCF kernel guards"
            [ test "RForAllElim rejects diverging non-total witness loop 0" <|
                \_ ->
                    let
                        prog =
                            programWithLoop

                        res =
                            Spec.replaySteps prog
                                [ ( RRefl (EVar "x"), [] )
                                , ( RForAllIntro "x", [ 0 ] )
                                , ( RForAllElim (EApp (EVar "M.loop") (EInt 0)), [ 1 ] )
                                ]
                    in
                    Expect.equal Nothing res
            , test "RBoolCases rejects non-total diverging scrutinee" <|
                \_ ->
                    let
                        prog =
                            programWithLoop

                        res =
                            Spec.replaySteps prog
                                [ ( RTrueIntro, [] )
                                , ( RBoolCases (EApp (EVar "M.loop") (EInt 0)), [ 0, 0 ] )
                                ]
                    in
                    Expect.equal Nothing res
            , test "RForAllIntro rejects generalizing variable free in assumptions" <|
                \_ ->
                    let
                        res =
                            Spec.replaySteps Elm.preludeProgram
                                [ ( RAssume (FEq (EVar "x") (EInt 0)), [] )
                                , ( RForAllIntro "x", [ 0 ] )
                                ]
                    in
                    Expect.equal Nothing res
            , test "RCtorDisj rejects equal constructors" <|
                \_ ->
                    let
                        res =
                            Spec.replaySteps Elm.preludeProgram
                                [ ( RRefl (EBool True), [] )
                                , ( RCtorDisj, [ 0 ] )
                                ]
                    in
                    Expect.equal Nothing res
            , fuzz2 (Fuzz.intRange 0 12) (Fuzz.intRange -50 50) "replayReduce produces closed opaque Spec.Theorem matching Check.reduce" <|
                \fuel n ->
                    let
                        expr =
                            EPrim PAdd [ EInt n, EPrim PMul [ EInt 2, EInt 3 ] ]

                        reduced =
                            Check.reduce fuel Elm.preludeProgram expr
                    in
                    case Check.replayReduce fuel Elm.preludeProgram expr of
                        Just thm ->
                            Expect.all
                                [ \_ -> Expect.equal [] (Spec.assumptionsOf thm)
                                , \_ -> Expect.equal (FEq expr reduced) (Spec.conclusionOf thm)
                                ]
                                ()

                        Nothing ->
                            Expect.fail "replayReduce returned Nothing on valid arithmetic expression"
            ]
        , describe "Prover.Check DAG validator & certificate codec"
            [ test "accept rejects empty node list" <|
                \_ ->
                    Check.accept Elm.preludeProgram FTrue { goal = FTrue, nodes = [] }
                        |> Expect.equal False
            , test "accept rejects forward/out-of-bounds DAG reference" <|
                \_ ->
                    Check.accept Elm.preludeProgram (FEq (EInt 0) (EInt 0)) { goal = FEq (EInt 0) (EInt 0), nodes = [ NSym 0 ] }
                        |> Expect.equal False
            , test "accept rejects undischarged assumption" <|
                \_ ->
                    Check.accept Elm.preludeProgram FFalse { goal = FFalse, nodes = [ NAssume FFalse ] }
                        |> Expect.equal False
            , test "accept rejects negative NCompute fuel" <|
                \_ ->
                    Check.accept Elm.preludeProgram (FEq (EInt 0) (EInt 0)) { goal = FEq (EInt 0) (EInt 0), nodes = [ NCompute -1 0 (EInt 0) (EInt 0) ] }
                        |> Expect.equal False
            , test "accept agrees with expandToSpec + Spec.replaySteps on multi-node DAG" <|
                \_ ->
                    let
                        goal =
                            FImplies (FEq (EInt 1) (EInt 2)) FFalse

                        cert =
                            { goal = goal
                            , nodes =
                                [ NAssume (FEq (EInt 1) (EInt 2))
                                , NCtorDisj 0
                                , NDischarge (FEq (EInt 1) (EInt 2)) 1
                                ]
                            }

                        expanded =
                            Check.expandToSpec Elm.preludeProgram cert
                                |> Maybe.withDefault []
                    in
                    Expect.all
                        [ \_ -> Expect.equal True (Check.accept Elm.preludeProgram goal cert)
                        , \_ -> Expect.equal True (Spec.derives Elm.preludeProgram goal expanded)
                        , \_ -> Expect.equal True (Check.replayAccept Elm.preludeProgram goal cert)
                        ]
                        ()
            , fuzz (Fuzz.intRange -100 100) "Certificate JSON encode/decode round-trip preserves acceptance" <|
                \n ->
                    let
                        lhs =
                            EPrim PAdd [ EInt n, EInt 0 ]

                        rhs =
                            EInt n

                        goal =
                            FEq lhs rhs

                        cert =
                            { goal = goal
                            , nodes = [ NCompute 1 0 lhs rhs ]
                            }

                        roundTripped =
                            Main.encodeCertificate cert
                                |> JD.decodeValue Main.decodeCertificate
                    in
                    case roundTripped of
                        Ok decoded ->
                            Expect.all
                                [ \_ -> Expect.equal cert decoded
                                , \_ -> Expect.equal True (Check.accept Elm.preludeProgram goal decoded)
                                ]
                                ()

                        Err err ->
                            Expect.fail (JD.errorToString err)
            ]
        , describe "Prover.Prove end-to-end adversarial soundness"
            [ test "rejects false arithmetic claim 0 == 1" <|
                \_ ->
                    let
                        report =
                            Prove.verifyProject { requireSpec = True }
                                [ { path = "Bad.elm"
                                  , content = """module Bad exposing (..)
import Proof exposing (Proof, auto, claim, equal)

bad : Proof
bad =
    claim (equal 0 1) auto
"""
                                  }
                                ]
                    in
                    Expect.equal False report.ok
            , test "rejects Proof.todo hole with informative message" <|
                \_ ->
                    let
                        report =
                            Prove.verifyProject { requireSpec = False }
                                [ { path = "Hole.elm"
                                  , content = """module Hole exposing (..)
import Proof exposing (Proof, claim, equal, todo)

unfinished : Int -> Proof
unfinished x =
    claim (equal x x) todo
"""
                                  }
                                ]
                    in
                    Expect.all
                        [ \_ -> Expect.equal False report.ok
                        , \_ ->
                            report.results
                                |> List.head
                                |> Maybe.map (\r -> String.contains "Proof.todo" r.message)
                                |> Expect.equal (Just True)
                        ]
                        ()
            ]
        ]


programWithLoop : Program
programWithLoop =
    Elm.preludeProgram
        |> Elm.addFunc
            { name = "M.loop"
            , params = [ "x" ]
            , body = EPrim PAdd [ EInt 1, EApp (EVar "M.loop") (EVar "x") ]
            , isTotal = False
            }
