module ProverTest exposing (suite)

import Array
import Dict
import Expect
import Fuzz
import Json.Decode as JD
import Prover.Check as Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..), Program)
import Prover.Main as Main
import Prover.Prove as Prove
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Rule(..))
import Prover.Typing as Typing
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
                            EPrim PAnd [ EBool False, EApp (EGlobal "M.loop") (EInt 0) ]
                    in
                    Elm.stepTotal prog expr
                        |> Expect.equal (Just (EBool False))
            , test "CBV beta does NOT discard diverging argument (\\_ -> False) (loop 0)" <|
                \_ ->
                    let
                        prog =
                            programWithLoop

                        expr =
                            EApp (ELam "_" (EBool False)) (EApp (EGlobal "M.loop") (EInt 0))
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
                        [ \_ -> Expect.equal False (Elm.isTotalExpr prog (EApp (EGlobal "M.loop") (EInt 0)))
                        , \_ -> Expect.equal False (Elm.isTotalExpr prog (ELam "_" (EApp (EGlobal "M.loop") (EInt 0))))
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
                            , body = EPrim PAdd [ EInt 1, EApp (EGlobal "M.loop") (EVar "x") ]
                            , isTotal = False
                            }

                        growDecl =
                            { name = "M.grow"
                            , params = [ "n" ]
                            , body = EApp (EGlobal "M.grow") (EPrim PAdd [ EVar "n", EInt 1 ])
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
                            { name = "M.ping", params = [ "n" ], body = EApp (EGlobal "M.pong") (EVar "n"), isTotal = False }

                        pong =
                            { name = "M.pong", params = [ "n" ], body = EApp (EGlobal "M.ping") (EVar "n"), isTotal = False }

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
                                , ( RForAllIntro (Elm.Binder "x" (Elm.Named "Int" [])), [ 0 ] )
                                , ( RForAllElim (EApp (EGlobal "M.loop") (EInt 0)), [ 1 ] )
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
                                , ( RBoolCases (EApp (EGlobal "M.loop") (EInt 0)), [ 0, 0 ] )
                                ]
                    in
                    Expect.equal Nothing res
            , test "RForAllIntro rejects generalizing variable free in assumptions" <|
                \_ ->
                    let
                        res =
                            Spec.replaySteps Elm.preludeProgram
                                [ ( RAssume (FEq (EVar "x") (EInt 0)), [] )
                                , ( RForAllIntro (Elm.Binder "x" (Elm.Named "Int" [])), [ 0 ] )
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
        , describe "Kernel and certificate invariants"
            [ test "C001 C115 induction checks the constructor family and uses only fields of the exact type" <|
                \_ ->
                    let
                        original =
                            Elm.preludeProgram

                        prog =
                            Elm.addType { name = "List", ctors = [ { name = "::", arity = 2 } ] } original

                        xs =
                            Elm.Binder "xs" (Elm.Named "List" [ Typing.int ])

                        attack =
                            [ NAssume FFalse, NInduct "List" xs FFalse [ ( "::", [ "h", "t" ] ) ] [ 0 ], NForAllElim (ECtor "[]" []) 1 ]

                        tree a =
                            Elm.Named "M.Tree" [ a ]

                        parent =
                            tree (Elm.Generic "a")

                        fields =
                            [ Elm.Named "List" [ parent ], Elm.Named "Other.Tree" [ Elm.Generic "a" ], tree Typing.int, parent ]

                        typed =
                            { original | constructors = Dict.singleton "M.Node" (List.foldr Typing.arrow parent fields) }
                    in
                    Expect.all
                        [ \_ -> agreement False prog FFalse attack
                        , \_ ->
                            Spec.inductionHypotheses typed (Elm.Binder "t" parent) FFalse "M.Node" [ "list", "other", "changed", "direct" ]
                                |> List.map Tuple.first
                                |> Expect.equal [ Spec.Guarded, Spec.Direct "direct" ]
                        , \_ ->
                            Spec.inductionHypotheses original xs FFalse "::" [ "head", "tail" ]
                                |> Expect.equal [ ( Spec.Direct "tail", FFalse ) ]
                        ]
                        ()
            , test "C002 C057 reject ill-sorted witnesses, specialization and case splits at inference" <|
                \_ ->
                    let
                        x =
                            Elm.Binder "x" Typing.int
                    in
                    Expect.all
                        [ \_ -> rejects [ NTrueIntro, NExistsIntro (EBool True) x FTrue 0 ]
                        , \_ -> rejects [ NTrueIntro, NForAllIntro x 0, NForAllElim (EString "one") 1 ]
                        , \_ -> rejects [ NTrueIntro, NBoolCases (EInt 0) 0 0 ]
                        , \_ -> rejects [ NAssume (FEq (EVar "a") (EInt 0)), NBoolCases (EVar "a") 0 0 ]
                        ]
                        ()
            , test "C003 no global or qualified local can be generalized" <|
                \_ ->
                    let
                        original =
                            Elm.preludeProgram

                        prog =
                            Elm.addFunc { name = "M.zero", params = [], body = EInt 0, isTotal = True }
                                { original | signatures = Dict.insert "M.zero" Typing.int original.signatures }

                        zero =
                            EGlobal "M.zero"

                        prefix =
                            [ NCompute 1 0 zero (EInt 0) ]
                    in
                    Expect.all
                        [ \_ -> agreement True prog (FEq zero (EInt 0)) prefix
                        , \_ -> agreement False prog (FEq (EInt 1) (EInt 0)) (prefix ++ [ NForAllIntro (Elm.Binder "M.zero" Typing.int) 0, NForAllElim (EInt 1) 1 ])
                        , \_ -> rejects [ NRefl (EVar "M.zero") ]
                        ]
                        ()
            , test "C061 C116 operational quantifiers preserve strict argument evaluation" <|
                \_ ->
                    let
                        fun =
                            ELam "y" (ELam "z" (EVar "y"))

                        arg =
                            EPrim PAdd [ EInt 1, EInt 1 ]

                        start =
                            EApp fun arg

                        prefix =
                            [ NStepRaw (EApp fun (EVar "x")), NFinish 0, NForAllIntro (Elm.Binder "x" Typing.int) 1 ]
                    in
                    Expect.all
                        [ \_ -> rejects (prefix ++ [ NForAllElim arg 2 ])
                        , \_ -> agreement True Elm.preludeProgram (FEval (EApp fun (EInt 2)) (ELam "z" (EInt 2))) (prefix ++ [ NForAllElim (EInt 2) 2 ])
                        , \_ -> agreement True Elm.preludeProgram (FEval start (ELam "z" (EInt 2))) [ NStepRaw start, NStepRaw (EApp fun (EInt 2)), NEvalTrans 0 1, NFinish 2 ]
                        , \_ -> rejects [ NEvalRefl start, NFinish 0 ]
                        , \_ -> agreement False Elm.preludeProgram (FReach start start) [ NEvalRefl start ]
                        ]
                        ()
            , test "C097 hidden local dependencies survive specialization and projection" <|
                \_ ->
                    let
                        nodes =
                            [ NTrueIntro, NForAllIntro (Elm.Binder "x" Typing.int) 0, NForAllElim (EVar "local") 1, NAndIntro 2 0, NAndRight 3 ]
                    in
                    Expect.all
                        [ \_ -> agreement False Elm.preludeProgram FTrue nodes
                        , \_ -> agreement True Elm.preludeProgram (FForAll (Elm.Binder "local" Typing.int) FTrue) (nodes ++ [ NForAllIntro (Elm.Binder "local" Typing.int) 4 ])
                        ]
                        ()
            , test "C034 C047 C049 long tables and compute traces use checked indices and bounded fuel" <|
                \_ ->
                    let
                        e =
                            EInt 42
                    in
                    Expect.all
                        [ \_ -> rejects [ NCompute 65537 0 e e ]
                        , \_ -> agreement True Elm.preludeProgram FTrue (List.repeat 10000 NTrueIntro)
                        , \_ -> agreement True Elm.preludeProgram (FEq e e) (List.repeat 1200 (NCompute 0 0 e e))
                        ]
                        ()
            , test "C066 universal substitution preserves shared conjunctions" <|
                \_ ->
                    let
                        leaf =
                            EInt 7

                        nodes =
                            NRefl (EVar "x") :: (doubleChain 0 ++ [ NForAllIntro (Elm.Binder "x" Typing.int) 23, NForAllElim leaf 24 ] ++ List.map NAndRight (List.range 25 47))
                    in
                    agreement True Elm.preludeProgram (FEq leaf leaf) nodes
            , test "C110 independent equal DAGs compare without expanding 2^23 leaves" <|
                \_ ->
                    let
                        nodes =
                            NTrueIntro :: (doubleChain 0 ++ (NTrueIntro :: (doubleChain 24 ++ (NBoolCases (EBool True) 23 47 :: List.map NAndLeft (List.range 48 70)))))
                    in
                    agreement True Elm.preludeProgram FTrue nodes
            , test "C111 each assumption is removed by its own discharge" <|
                \_ ->
                    let
                        item i =
                            FEq (EInt i) (EInt i)

                        add i =
                            [ NAssume (item i), NAndIntro (3 * i) (3 * i + 1), NAndLeft (3 * i + 2) ]

                        drop i =
                            [ NDischarge (item i) (600 + 3 * i), NRefl (EInt i), NModusPonens (601 + 3 * i) (602 + 3 * i) ]

                        many f =
                            List.concatMap f (List.range 0 199)

                        nodes =
                            NTrueIntro :: (many add ++ many drop)
                    in
                    agreement True Elm.preludeProgram FTrue nodes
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
            , body = EPrim PAdd [ EInt 1, EApp (EGlobal "M.loop") (EVar "x") ]
            , isTotal = False
            }


doubleChain : Int -> List CertNode
doubleChain first =
    List.range first (first + 22) |> List.map (\i -> NAndIntro i i)


rejects : List CertNode -> Expect.Expectation
rejects nodes =
    let
        prog =
            Elm.preludeProgram

        steps =
            Check.expandToSpec prog { goal = FTrue, nodes = nodes }
    in
    Expect.equal ( Nothing, Nothing )
        ( Check.foldNodes prog Array.empty nodes, Maybe.andThen (Spec.replaySteps prog) steps )


agreement : Bool -> Program -> Formula -> List CertNode -> Expect.Expectation
agreement expected prog goal nodes =
    let
        cert =
            { goal = goal, nodes = nodes }

        incremental =
            Check.foldNodes prog Array.empty nodes
                |> Maybe.andThen (Array.get (List.length nodes - 1))
                |> Maybe.map (Spec.closed goal)
                |> Maybe.withDefault False
    in
    Expect.equal ( expected, expected, expected )
        ( Check.accept prog goal cert, Check.replayAccept prog goal cert, incremental )
