module ProverTest exposing (suite)

import Array
import Dict
import Elm.Syntax.Node as Node
import Expect
import Fuzz
import Json.Decode as JD
import KernelCases exposing (agreement)
import NumericTest
import Prover.Check as Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..), Program)
import Prover.Goal as Goal
import Prover.Lower as Lower
import Prover.Main as Main
import Prover.Obligations as Obligations
import Prover.Prove as Prove
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Rule(..))
import Prover.Typing as Typing
import Prover.Verification as Verification exposing (ProofResult(..))
import Scale
import Test exposing (Test, describe, fuzz, fuzz2, test)


suite : Test
suite =
    describe "elm-prove kernel, checker, and soundness suite"
        [ KernelCases.suite
        , NumericTest.suite
        , Scale.suite
        , describe "Primitive replay boundaries"
            [ test "Every intermediate term is bounded, including discarded facts" <|
                \_ ->
                    let
                        values n =
                            Elm.listFrom (List.repeat n (EInt 0)) (ECtor "[]" [])

                        double n =
                            EApp (ELam "xs" (ECtor "Pair" [ EVar "xs", EVar "xs" ])) (values n)

                        check node expected n =
                            agreement expected Elm.preludeProgram FTrue [ node (double n), NTrueIntro ]
                    in
                    Expect.all
                        [ \_ -> agreement False Elm.preludeProgram FTrue [ NRefl (values 66000), NTrueIntro ]
                        , \_ -> Expect.all (List.map (\node _ -> check node True 8) [ NStepTotal, NStepRaw, NDelta ]) ()
                        , \_ -> Expect.all (List.map (\node _ -> check node False 33000) [ NStepTotal, NStepRaw, NDelta ]) ()
                        ]
                        ()
            , test "Specialization rechecks arithmetic behind an unadmitted definition" <|
                \_ -> Expect.all [ \_ -> specialization False True 5, \_ -> specialization False False Elm.safeMax ] ()
            , test "An unrelated free argument does not hide a concrete arithmetic operation" <|
                \_ -> Expect.all [ \_ -> specialization True True 5, \_ -> specialization True False Elm.safeMax ] ()
            , test "Arithmetic specialization includes delayed lambda bodies" <|
                \_ -> boundary delayed
            , test "An unrelated flag does not block a recursive function's selected branch" <|
                \_ -> boundary recursive
            , test "Arithmetic on both results of a symbolic choice retains its enclosing operation" <|
                \_ -> boundary conditionalOperand
            , test "A concrete decreasing argument survives an intervening symbolic branch" <|
                \_ -> boundary decreasing
            , test "A structural comparison cannot hide a strict payload" <|
                \_ -> boundary compared
            , test "Numeric cancellation, monotonicity and comparison laws require their full domains" <|
                \_ ->
                    let
                        x =
                            EVar "x"

                        c =
                            EVar "c"

                        holds op a b =
                            FEq (EPrim op [ a, b ]) (EBool True)

                        compareLaw op opposite =
                            FImplies (FEq (EPrim op [ x, c ]) (EBool False)) (holds opposite c x)

                        square =
                            EPrim PMul [ x, x ]

                        check domain ok ( ax, conclusion ) =
                            let
                                a =
                                    Elm.Binder "x" domain

                                b =
                                    Elm.Binder "c" domain
                            in
                            agreement ok
                                Elm.preludeProgram
                                (FForAll a (FForAll b conclusion))
                                [ NIntAxiom ax, NForAllIntro b 0, NForAllIntro a 1 ]

                        cases ax =
                            [ \_ -> check Typing.int True ax
                            , \_ -> check (Elm.Restricted Elm.Numeric "n") False ax
                            ]
                    in
                    Expect.all
                        (List.concatMap cases
                            [ ( AxSubSelf square, FEq (EPrim PSub [ square, square ]) (EInt 0) )
                            , ( AxLeAddMono x (EInt 0) c, FImplies (holds PLe x (EInt 0)) (holds PLe (EPrim PAdd [ x, c ]) (EPrim PAdd [ EInt 0, c ])) )
                            , ( AxEqBoolRefl x, holds PEq x x )
                            , ( AxLeRefl x, holds PLe x x )
                            , ( AxNotLeToGt x c, compareLaw PLe PLt )
                            , ( AxNotLtToLe x c, compareLaw PLt PLe )
                            ]
                            ++ [ \_ -> check Typing.bool True ( AxEqBoolRefl x, holds PEq x x )
                               , \_ -> check (Typing.atom "String") True ( AxLeRefl x, holds PLe x x )
                               , \_ -> check (Elm.Restricted Elm.Ordered "a") False ( AxLeRefl x, holds PLe x x )
                               , \_ -> check (Elm.Restricted Elm.Equality "a") False ( AxEqBoolRefl (ECtor "Just" [ x ]), holds PEq (ECtor "Just" [ x ]) (ECtor "Just" [ x ]) )
                               ]
                        )
                        ()
            , test "Order cancellation generalizes only over integers" <|
                \_ ->
                    let
                        x =
                            EVar "x"

                        add value =
                            EPrim PAdd [ value, EInt 2 ]

                        le a b =
                            FEq (EPrim PLe [ a, b ]) (EBool True)

                        check expected domain =
                            let
                                binder =
                                    Elm.Binder "x" domain

                                conclusion =
                                    FImplies (le (add x) (add (EInt 1))) (le x (EInt 1))
                            in
                            agreement expected
                                Elm.preludeProgram
                                (FForAll binder conclusion)
                                [ NIntAxiom (AxLeAddCancel x (EInt 1) (EInt 2)), NForAllIntro binder 0 ]
                    in
                    Expect.all [ \_ -> check True Typing.int, \_ -> check False (Elm.Restricted Elm.Numeric "number") ] ()
            , test "Existential replay requires ordered, unique private collection keys" <|
                \_ ->
                    Expect.all
                        [ \_ -> collection "Dict" True 2
                        , \_ -> collection "Dict" False 1
                        , \_ -> collection "Set" True 2
                        , \_ -> collection "Set" False 1
                        , \_ -> collection "Set" False 0
                        ]
                        ()
            , test "A termination measure must cover the function's declared domain" <|
                \_ ->
                    let
                        one =
                            Typing.atom "M.One"

                        core =
                            Elm.preludeProgram

                        x =
                            EVar "x"

                        y =
                            EVar "y"

                        body =
                            EIf (EPrim PEq [ x, y ]) (EBool True) (EApp (EApp (EGlobal "M.f") x) y)

                        obligations domain =
                            { core | constructors = Dict.singleton "M.Only" one }
                                |> Elm.addType { name = "M.One", ctors = [ { name = "M.Only", arity = 0 } ] }
                                |> withFunction "M.weight" [ "x" ] (Typing.arrow one Typing.int) (EInt 0)
                                |> withFunction "M.f" [ "x", "y" ] (Typing.arrow domain (Typing.arrow domain Typing.bool)) body
                                |> Spec.prepare
                                |> Result.map (\env -> Spec.measureObligations (Spec.program env) "M.f" (EApp (EGlobal "M.weight") x) |> Maybe.map List.length)
                    in
                    Expect.equal ( Ok (Just 1), Ok Nothing ) ( obligations one, obligations (Elm.Restricted Elm.Equality "a") )
            , test "Countdown evidence requires explicit Int and never narrows polymorphic number" <|
                \_ ->
                    let
                        polyReport =
                            Prove.verifyProject
                                [ { path = "Down.elm"
                                  , content = """module Down exposing (..)
import Proof exposing (..)
step n = n <= 0 || step (n - 1)
termination n = terminatesBy (step n) n
"""
                                  }
                                ]

                        intReport =
                            Prove.verifyProject
                                [ { path = "Down.elm"
                                  , content = """module Down exposing (..)
import Proof exposing (..)
step : Int -> Bool
step n = n <= 0 || step (n - 1)
termination n = terminatesBy (step n) n
"""
                                  }
                                ]
                    in
                    Expect.equal
                        ( ( False, Just False ), ( True, Just True, Just (Typing.arrow Typing.int Typing.bool) ) )
                        ( ( Verification.succeeded polyReport, Dict.get "Down.step" polyReport.program.funcs |> Maybe.map .isTotal )
                        , ( Verification.succeeded intReport, Dict.get "Down.step" intReport.program.funcs |> Maybe.map .isTotal, Dict.get "Down.step" intReport.program.signatures )
                        )
            ]
        , describe "Prover.Elm operational semantics & totality"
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
            [ test "An unbound declaration cannot be generalized and specialized to prove 0 = 1" <|
                \_ ->
                    let
                        raw body =
                            withFunction "M.c" [] Typing.int body Elm.preludeProgram

                        zero =
                            EInt 0

                        one =
                            EInt 1

                        attack env =
                            Spec.prove env
                                (FEq zero one)
                                [ ( RDelta (EGlobal "M.c"), [] )
                                , ( RForAllIntro (Elm.Binder "x" Typing.int), [ 0 ] )
                                , ( RForAllElim zero, [ 1 ] )
                                , ( RForAllElim one, [ 1 ] )
                                , ( RSym, [ 2 ] )
                                , ( RTrans, [ 4, 3 ] )
                                ]

                        forged =
                            Spec.prepare (raw (EVar "x"))
                    in
                    Expect.all
                        [ \_ -> Expect.equal (Err [ "M.c: Unbound variable x" ]) (Result.map attack forged)
                        , \_ -> agreement True (raw zero) (FEq (EGlobal "M.c") zero) [ NDelta (EGlobal "M.c") ]
                        ]
                        ()
            , test "Lexical binders cannot hide a global cycle" <|
                \_ ->
                    let
                        loop =
                            withFunction "M.loop" [] Typing.int (ELet "M.loop" Nothing EUnit (EGlobal "M.loop")) Elm.preludeProgram
                    in
                    case Dict.get "M.loop" loop.funcs of
                        Nothing ->
                            Expect.fail "Missing loop"

                        Just fn ->
                            Expect.equal ( False, Nothing )
                                ( Elm.recursionDescends loop fn, Result.toMaybe (Spec.prepare loop) )
            , test "Preparation validates signatures, constructor schemes and all binding scopes" <|
                \_ ->
                    let
                        core =
                            Elm.preludeProgram

                        ctor =
                            { name = "M.Box", arity = 1 }

                        box scheme =
                            Elm.addType { name = "M.Box", ctors = [ ctor ] } { core | constructors = Dict.singleton ctor.name scheme }

                        result =
                            Elm.Named "M.Box" [ Elm.Generic "a" ]

                        invalid =
                            [ withFunction "M.c" [] Typing.int (EBool True) core
                            , withFunction "M.c" [ "x", "x" ] (Typing.arrow Typing.int (Typing.arrow Typing.int Typing.int)) (EVar "x") core
                            , withFunction "M.c" [] Typing.int (ELet "M.x" Nothing EUnit (EInt 1)) core
                            , { core | signatures = Dict.singleton "M.missing" Typing.int }
                            , { core | signatures = Dict.singleton "Basics.identity" Typing.int }
                            , { core | constructors = Dict.singleton "Just" Typing.int }
                            , box (Typing.arrow (Elm.Generic "other") result)
                            , box (Typing.arrow Typing.int Typing.int)
                            , box result
                            ]
                    in
                    Expect.equal ( True, [] )
                        ( Spec.prepare (box (Typing.arrow (Elm.Generic "a") result)) |> Result.toMaybe |> (/=) Nothing
                        , List.filterMap (Spec.prepare >> Result.toMaybe) invalid
                        )
            , test "A producer cannot admit a loop or retain totality after changing a dependency" <|
                \_ ->
                    let
                        base =
                            withFunction "M.base" [ "n" ] (Typing.arrow Typing.int Typing.int)

                        original =
                            Elm.preludeProgram
                                |> base (EInt 1)
                                |> withFunction "M.caller" [] Typing.int (EApp (EGlobal "M.base") (EInt 1))
                                |> Spec.prepare

                        changed env =
                            Spec.program env |> base (EApp (EGlobal "M.base") (EVar "n")) |> Spec.prepare

                        total env =
                            Elm.isTotalExpr (Spec.program env) (EGlobal "M.caller")

                        compareEnvs first second =
                            ( total first, total second, Spec.step first RTrueIntro [] |> Maybe.andThen (\t -> Spec.step second RAndIntro [ t, t ]) )
                    in
                    Expect.equal (Ok ( True, False, Nothing )) (Result.map2 compareEnvs original (Result.andThen changed original))
            , test "Preparation restores the trusted core and ignores a forged totality flag" <|
                \_ ->
                    let
                        fake =
                            { name = "Basics.modBy", params = [ "d", "x" ], body = EInt 7, isTotal = True }
                    in
                    Spec.prepare (Elm.addFunc fake Elm.preludeProgram)
                        |> Result.map (Spec.program >> .funcs >> Dict.get fake.name)
                        |> Expect.equal (Ok (Dict.get fake.name Elm.preludeProgram.funcs))
            , test "Specialization checks a concrete intermediate even with another symbolic argument" <|
                \_ ->
                    let
                        cancel =
                            EPrim PSub [ EPrim PAdd [ EVar "x", EInt 2 ], EInt 2 ]

                        body =
                            ECtor "Pair" [ cancel, EVar "other" ]

                        accepted term n =
                            Spec.replaySteps prelude
                                [ ( RRefl term, [] )
                                , ( RForAllIntro (Elm.Binder "n" Typing.int), [ 0 ] )
                                , ( RForAllElim (EInt n), [ 1 ] )
                                ]
                                /= Nothing

                        both term =
                            ( accepted term (Elm.safeMax - 2), accepted term Elm.safeMax )
                    in
                    Expect.equal (List.repeat 3 ( True, False ))
                        (List.map both
                            [ EApp (ELam "x" body) (EVar "n")
                            , ELet "x" Nothing (EVar "n") body
                            , ELet "y" Nothing (EVar "n") (EIf (EVar "b") (EApp (ELam "x" cancel) (EVar "y")) (EInt 0))
                            ]
                        )
            , test "RForAllElim rejects diverging non-total witness loop 0" <|
                \_ ->
                    Spec.prepare programWithLoop
                        |> Result.map
                            (\env ->
                                Spec.replaySteps env
                                    [ ( RRefl (EVar "x"), [] )
                                    , ( RForAllIntro (Elm.Binder "x" Typing.int), [ 0 ] )
                                    , ( RForAllElim (EApp (EGlobal "M.loop") (EInt 0)), [ 1 ] )
                                    ]
                            )
                        |> Expect.equal (Ok Nothing)
            , test "RBoolCases rejects non-total diverging scrutinee" <|
                \_ ->
                    Spec.prepare programWithLoop
                        |> Result.map (\env -> Spec.replaySteps env [ ( RTrueIntro, [] ), ( RBoolCases (EApp (EGlobal "M.loop") (EInt 0)), [ 0, 0 ] ) ])
                        |> Expect.equal (Ok Nothing)
            , test "RForAllIntro rejects generalizing variable free in assumptions" <|
                \_ ->
                    let
                        res =
                            Spec.replaySteps prelude
                                [ ( RAssume (FEq (EVar "x") (EInt 0)), [] )
                                , ( RForAllIntro (Elm.Binder "x" (Elm.Named "Int" [])), [ 0 ] )
                                ]
                    in
                    Expect.equal Nothing res
            , test "RCtorDisj rejects equal constructors" <|
                \_ ->
                    let
                        res =
                            Spec.replaySteps prelude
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
                            Check.reduce fuel prelude expr
                    in
                    case Check.replayReduce fuel prelude expr of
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
                    Check.accept prelude FTrue { goal = FTrue, nodes = [] }
                        |> Expect.equal False
            , test "accept rejects forward/out-of-bounds DAG reference" <|
                \_ ->
                    Check.accept prelude (FEq (EInt 0) (EInt 0)) { goal = FEq (EInt 0) (EInt 0), nodes = [ NSym 0 ] }
                        |> Expect.equal False
            , test "accept rejects undischarged assumption" <|
                \_ ->
                    Check.accept prelude FFalse { goal = FFalse, nodes = [ NAssume FFalse ] }
                        |> Expect.equal False
            , test "accept rejects negative NCompute fuel" <|
                \_ ->
                    Check.accept prelude (FEq (EInt 0) (EInt 0)) { goal = FEq (EInt 0) (EInt 0), nodes = [ NCompute -1 0 (EInt 0) (EInt 0) ] }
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
                            Check.expandToSpec prelude cert
                                |> Maybe.withDefault []
                    in
                    Expect.all
                        [ \_ -> Expect.equal True (Check.accept prelude goal cert)
                        , \_ -> Expect.equal True (Spec.derives prelude goal expanded)
                        , \_ -> Expect.equal True (Check.replayAccept prelude goal cert)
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
                                , \_ -> Expect.equal True (Check.accept prelude goal decoded)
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
            , test "Case exclusions share the caller guards until a protected call needs them" <|
                \_ ->
                    let
                        last =
                            16384

                        arm n =
                            ( PInt n, EInt n )

                        caller =
                            { name = "M.caller"
                            , params = [ "n" ]
                            , body = ECase (EVar "n") (List.map arm (List.range 1 last) ++ [ ( PInt 0, EApp (EGlobal "M.need") (EInt 0) ) ])
                            , isTotal = False
                            }

                        excluded n =
                            FEq (ECase (EVar "n") [ ( PInt n, EBool True ), ( PWild, EBool False ) ]) (EBool False)
                    in
                    case Spec.contractSites (\_ rhs -> rhs) Nothing "M.need" 1 caller [ FTrue ] of
                        Ok [ ( [], guards, [ EInt 0 ] ) ] ->
                            Expect.equal ( last + 2, [ FTrue, excluded 1 ], [ FEq (EVar "n") (EInt 0), excluded last ] )
                                ( List.length guards, List.take 2 guards, List.take 2 (List.reverse guards) )

                        _ ->
                            Expect.fail "Expected exactly the final call"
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
            , test "C040 2000 distinct 65k-node Both DAGs reject in O(1) without structural walk" <|
                \_ ->
                    let
                        build start =
                            let
                                step k ( rev, a, b ) =
                                    let
                                        na =
                                            start + 2 + 2 * k

                                        nb =
                                            na + 1
                                    in
                                    ( NAndIntro b a :: NAndIntro a b :: rev, na, nb )

                                ( revNodes, aEnd, bEnd ) =
                                    List.foldl step ( [ NOrLeft FFalse start, NTrueIntro ], start, start + 1 ) (List.range 0 13)
                            in
                            ( List.reverse revNodes, aEnd, bEnd )

                        ( tree1, a1, b1 ) =
                            build 0

                        nodes =
                            tree1 ++ List.repeat 2000 (NAndIntro a1 b1) ++ [ NTrueIntro ]
                    in
                    Expect.equal False (Check.accept Spec.prelude FTrue { goal = FTrue, nodes = nodes })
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
                            Prove.verifyProject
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
                    Expect.equal False (Verification.succeeded report)
            , test "rejects Proof.todo hole with informative message" <|
                \_ ->
                    let
                        report =
                            Prove.verifyProject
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
                        [ \_ -> Expect.equal False (Verification.succeeded report)
                        , \_ ->
                            case report.results of
                                [ Rejected _ _ _ message ] ->
                                    Expect.equal True (String.contains "Proof.todo" message)

                                _ ->
                                    Expect.fail "Expected one rejected proof"
                        ]
                        ()
            ]
        ]


prelude : Spec.Environment
prelude =
    Spec.prelude


withFunction : String -> List String -> Elm.Sort -> Expr -> Program -> Program
withFunction name params signature body prog =
    Elm.addFunc { name = name, params = params, body = body, isTotal = True }
        { prog | signatures = Dict.insert name signature prog.signatures }


programWithLoop : Program
programWithLoop =
    let
        core =
            Elm.preludeProgram
    in
    Elm.addFunc { name = "M.loop", params = [ "x" ], body = EApp (EGlobal "M.loop") (EVar "x"), isTotal = False }
        { core | signatures = Dict.singleton "M.loop" (Typing.arrow Typing.int (Elm.Generic "a")) }


doubleChain : Int -> List CertNode
doubleChain first =
    List.range first (first + 22) |> List.map (\i -> NAndIntro i i)


rejects : List CertNode -> Expect.Expectation
rejects nodes =
    let
        prog =
            prelude

        steps =
            Check.expandToSpec prog { goal = FTrue, nodes = nodes }
    in
    Expect.equal ( Nothing, Nothing )
        ( Check.foldNodes prog Array.empty nodes, Maybe.andThen (Spec.replaySteps prog) steps )


specialization : Bool -> Bool -> Int -> Expect.Expectation
specialization withFlag expected value =
    let
        n =
            EVar "n"

        b =
            EVar "b"

        cancel =
            EPrim PSub [ EPrim PAdd [ n, EInt 2 ], EInt 2 ]

        ax =
            NIntAxiom (AxAddSub n (EInt 2))

        conditional =
            EIf (EBool True) cancel (EPrim PModBy [ EInt 0, n ])

        f =
            EApp (EGlobal "M.f") n

        call name =
            EApp (EApp (EGlobal name) n) b

        sign =
            Typing.arrow Typing.int (Typing.arrow Typing.bool Typing.int)

        prog =
            Elm.preludeProgram
                |> withFunction "M.f" [ "n" ] (Typing.arrow Typing.int Typing.int) conditional
                |> withFunction "M.cancel" [ "n", "b" ] sign cancel
                |> withFunction "M.outer" [ "n", "b" ] sign (EIf b (call "M.cancel") n)

        flag =
            Elm.Binder "b" Typing.bool

        ( body, steps ) =
            if withFlag then
                ( FForAll flag (FEq (call "M.outer") (EIf b n n))
                , [ NDelta (call "M.outer")
                  , NDelta (call "M.cancel")
                  , ax
                  , NTrans 1 2
                  , NSubst "slot" (FEq (call "M.outer") (EIf b (EVar "slot") n)) 3 0
                  , NForAllIntro flag 4
                  ]
                )

            else
                ( FEq f n, [ NDelta f, NDelta conditional, ax, NTrans 0 1, NTrans 3 2 ] )

        index =
            List.length steps
    in
    agreement expected
        prog
        (Spec.substFormula "n" (EInt value) body)
        (steps ++ [ NForAllIntro (Elm.Binder "n" Typing.int) (index - 1), NForAllElim (EInt value) index ])


boundary : (Bool -> Int -> Expect.Expectation) -> Expect.Expectation
boundary check =
    Expect.all [ \_ -> check True (Elm.safeMax - 2), \_ -> check False Elm.safeMax ] ()


delayed : Bool -> Int -> Expect.Expectation
delayed expected value =
    let
        n =
            EVar "n"

        left =
            ELam "u" (EPrim PSub [ EPrim PAdd [ n, EInt 2 ], EInt 2 ])

        body =
            FEq left (ELam "u" n)
    in
    agreement expected
        Elm.preludeProgram
        (Spec.substFormula "n" (EInt value) body)
        [ NIntAxiom (AxAddSub n (EInt 2))
        , NRefl left
        , NSubst "slot" (FEq left (ELam "u" (EVar "slot"))) 0 1
        , NForAllIntro (Elm.Binder "n" Typing.int) 2
        , NForAllElim (EInt value) 3
        ]


recursive : Bool -> Int -> Expect.Expectation
recursive expected value =
    let
        n =
            EVar "n"

        call =
            EApp (EApp (EGlobal "M.rec") n) (EVar "b")

        definition =
            EIf (EBool True) (EPrim PSub [ EPrim PAdd [ n, EInt 2 ], EInt 2 ]) call

        program body =
            withFunction "M.rec" [ "n", "b" ] (Typing.arrow Typing.int (Typing.arrow Typing.bool Typing.int)) body Elm.preludeProgram

        choice =
            ECase (EVar "b")
                [ ( PBool True, EPrim PSub [ EPrim PAdd [ n, EInt 2 ], EInt 2 ] )
                , ( PBool False, EApp (EApp (EGlobal "M.rec") n) (EBool True) )
                ]

        flag =
            Elm.Binder "b" Typing.bool

        check body right steps index =
            agreement expected
                (program body)
                (Spec.substFormula "n" (EInt value) (FForAll flag (FEq call right)))
                (steps ++ [ NForAllIntro flag index, NForAllIntro (Elm.Binder "n" Typing.int) (index + 1), NForAllElim (EInt value) (index + 2) ])
    in
    Expect.all
        [ \_ -> check choice call [ NRefl call ] 0
        , \_ ->
            check definition
                n
                [ NDelta call
                , NDelta definition
                , NIntAxiom (AxAddSub n (EInt 2))
                , NTrans 0 1
                , NTrans 3 2
                ]
                4
        ]
        ()


conditionalOperand : Bool -> Int -> Expect.Expectation
conditionalOperand expected value =
    let
        flag =
            Elm.Binder "b" Typing.bool

        bound context =
            let
                operand =
                    EIf (EVar "b") (EPrim PSub [ EInt value, EInt 0 ]) (EInt 0)

                term =
                    context operand (EPrim PSub [ EPrim PAdd [ EVar "v", EInt 2 ], EInt 2 ])
            in
            agreement expected Elm.preludeProgram (FForAll flag (FEq term term)) [ NRefl term, NForAllIntro flag 0 ]

        check term =
            let
                law =
                    AxAddSub term (EInt 2)
            in
            agreement expected
                Elm.preludeProgram
                (FForAll flag (FEq (EPrim PSub [ EPrim PAdd [ term, EInt 2 ], EInt 2 ]) term))
                [ NIntAxiom law, NForAllIntro flag 0 ]
    in
    Expect.all
        [ \_ -> check (EIf (EVar "b") (EInt value) (EInt 0))
        , \_ -> check (ECase (EVar "b") [ ( PBool True, EInt 0 ), ( PBool False, EInt value ) ])
        , \_ -> check (ECase (ECtor "Pair" [ EVar "b", EInt value ]) [ ( PCtor "Pair" [ PBool True, PVar "n" ], EVar "n" ), ( PWild, EInt 0 ) ])
        , \_ -> bound (ELet "v" Nothing)
        , \_ -> bound (\operand body -> EApp (ELam "v" body) operand)
        ]
        ()


decreasing : Bool -> Int -> Expect.Expectation
decreasing expected value =
    let
        b =
            EVar "b"

        n =
            EVar "n"

        empty =
            ECtor "[]" []

        one =
            Elm.listFrom [ EUnit ] empty

        call xs =
            EApp (EApp (EApp (EGlobal "M.f") xs) b) n

        choose yes =
            EIf b yes (EInt 0)

        body xs =
            ECase xs
                [ ( PCtor "[]" [], EPrim PSub [ EPrim PAdd [ n, EInt 2 ], EInt 2 ] )
                , ( PCtor "::" [ PWild, PVar "rest" ], choose (call (EVar "rest")) )
                ]

        signature =
            Typing.arrow (Elm.Named "List" [ Typing.atom "Unit" ]) (Typing.arrow Typing.bool (Typing.arrow Typing.int Typing.int))

        theorem =
            FForAll (Elm.Binder "b" Typing.bool) (FEq (call one) (choose n))
    in
    agreement expected
        (withFunction "M.f" [ "xs", "b", "n" ] signature (body (EVar "xs")) Elm.preludeProgram)
        (Spec.substFormula "n" (EInt value) theorem)
        [ NDelta (call one)
        , NDelta (body one)
        , NTrans 0 1
        , NDelta (call empty)
        , NDelta (body empty)
        , NTrans 3 4
        , NIntAxiom (AxAddSub n (EInt 2))
        , NTrans 5 6
        , NSubst "slot" (FEq (call one) (choose (EVar "slot"))) 7 2
        , NForAllIntro (Elm.Binder "b" Typing.bool) 8
        , NForAllIntro (Elm.Binder "n" Typing.int) 9
        , NForAllElim (EInt value) 10
        ]


compared : Bool -> Int -> Expect.Expectation
compared expected value =
    let
        flag =
            Elm.Binder "b" Typing.bool

        payload =
            EIf (EVar "b") (EPrim PAdd [ EPrim PSub [ EInt value, EInt 0 ], EInt 2 ]) (EInt 0)

        term =
            EPrim PEq [ ECtor "Just" [ payload ], ECtor "Nothing" [] ]
    in
    agreement expected Elm.preludeProgram (FForAll flag (FEq term (EBool False))) [ NCompute 1 0 term (EBool False), NForAllIntro flag 0 ]


collection : String -> Bool -> Int -> Expect.Expectation
collection name expected key =
    let
        item k v =
            if name == "Dict" then
                ECtor "Pair" [ EInt k, EInt v ]

            else
                EInt k

        items =
            Elm.listFrom [ item 1 2, item key 3 ] (ECtor "[]" [])

        witness =
            ECtor ("$" ++ name) [ items ]

        literal =
            if name == "Dict" then
                "[(1,2),(" ++ String.fromInt key ++ ",3)]"

            else
                "[1," ++ String.fromInt key ++ "]"

        files =
            [ { path = "Witness.elm"
              , content = "module Witness exposing (..)\nimport " ++ name ++ "\nimport Proof exposing (..)\np = claim (exists (\\s -> equal (" ++ name ++ ".toList s) " ++ literal ++ ")) todo\n"
              }
            ]

        verify env ( _, goal ) =
            case goal of
                FExists binder ((FEq left right) as body) ->
                    let
                        compute =
                            NCompute 16 0 (Elm.subst binder.name witness left) right

                        nodes =
                            [ compute, NExistsIntro witness binder body 0 ]

                        report =
                            Prove.replayProject files [ { name = "Witness.p", certificate = { goal = goal, nodes = nodes } } ]

                        hidden =
                            withFunction "M.hidden" [] binder.sort witness (Spec.program env)

                        global =
                            EGlobal "M.hidden"

                        viaGlobal =
                            [ NCompute 17 0 (Elm.subst binder.name global left) right, NExistsIntro global binder body 0 ]

                        outcome =
                            case report.results of
                                [ Verified _ ] ->
                                    "accepted"

                                [ Rejected _ _ _ reason ] ->
                                    reason

                                _ ->
                                    "missing"
                    in
                    Expect.all
                        [ \_ -> Expect.equal [] report.errors
                        , \_ -> Expect.equal expected (Verification.succeeded report)
                        , \_ ->
                            Expect.equal
                                (if expected then
                                    "accepted"

                                 else
                                    "Check.accept rejected certificate for the source obligation"
                                )
                                outcome
                        , \_ -> agreement True (Spec.program env) FTrue [ compute, NTrueIntro ]
                        , \_ -> agreement expected (Spec.program env) goal nodes
                        , \_ ->
                            if expected then
                                agreement True hidden goal viaGlobal

                            else
                                Expect.equal (Err [ "M.hidden: invalid declaration value or term budget" ]) (Spec.prepare hidden |> Result.map (\p -> Check.accept p goal { goal = goal, nodes = viaGlobal }))
                        ]
                        ()

                _ ->
                    Expect.fail "Expected an existential equality"
    in
    case Lower.parseAllFiles files |> Result.andThen Lower.lowerAllModules |> Result.map (Tuple.mapSecond .declarations) of
        Ok ( env, [ decl ] ) ->
            case Goal.extractTopGoal decl.env [] (Node.value (Node.value decl.func.declaration).expression) of
                Ok goal ->
                    verify env goal

                Err reason ->
                    Expect.fail reason

        Err errors ->
            Expect.fail (String.join "\n" errors)

        _ ->
            Expect.fail "Missing witness obligation"
