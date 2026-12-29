module KernelCases exposing (agreement, cases, suite)

{-| Independent expected judgments for mutation testing. Inspect both
incremental and expanded replay, including the open assumptions. A rule
producing the right conclusion under the wrong assumptions is a failure.
-}

import Array
import Dict
import Expect
import Prover.Check as Check exposing (CertNode(..))
import Prover.Elm as Elm exposing (Expr(..), PrimOp(..))
import Prover.Numeric as Num
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Rule(..))
import Prover.Typing as Typing
import Test exposing (Test, describe, test)


env : Spec.Environment
env =
    Spec.prelude


judgment : String -> Maybe ( List Formula, Formula ) -> List CertNode -> Test
judgment label expected nodes =
    test label <|
        \_ ->
            let
                summarize =
                    Maybe.map (\thm -> ( Spec.assumptionsOf thm, Spec.conclusionOf thm ))

                incremental =
                    Check.foldNodes env Array.empty nodes
                        |> Maybe.andThen (Array.get (List.length nodes - 1))
                        |> summarize

                expanded =
                    Check.expandToSpec env { goal = FTrue, nodes = nodes }
                        |> Maybe.andThen (Spec.replaySteps env)
                        |> summarize
            in
            Expect.equal ( expected, expected ) ( incremental, expanded )


cases : (String -> Maybe ( List Formula, Formula ) -> List CertNode -> a) -> List a
cases make =
    let
        valid name =
            make name << Just

        invalid name =
            make name Nothing

        x =
            Elm.Binder "x" Typing.int

        m =
            Elm.Binder "m" (Elm.Named "Maybe" [ Typing.int ])

        two =
            EInt 2

        sum =
            EPrim PAdd [ EInt 1, EInt 1 ]

        fact =
            FEq sum two

        bad =
            FEq (EBool True) (EBool False)

        just n =
            ECtor "Just" [ EInt n ]

        pair =
            FEq (just 1) (just 2)

        template =
            FEq (EVar "x") (EVar "x")

        conjunction =
            [ NTrueIntro, NRefl two, NAndIntro 0 1 ]

        disjunction =
            [ NTrueIntro, NOrLeft FFalse 0, NDischarge FTrue 0, NDischarge FFalse 0 ]

        negateFalse =
            [ NAssume FFalse, NDischarge FFalse 0, NNotIntro FFalse 1 ]

        natural =
            FForAll x (FImplies (FEq (EPrim PLe [ EInt 0, EVar "x" ]) (EBool True)) FTrue)

        branches =
            [ ( "Nothing", [] ), ( "Just", [ "value" ] ) ]
    in
    [ valid "TrueIntro" ( [], FTrue ) [ NTrueIntro ]
    , valid "Assume" ( [ FFalse ], FFalse ) [ NAssume FFalse ]
    , valid "Discharge" ( [], FImplies FFalse FFalse ) [ NAssume FFalse, NDischarge FFalse 0 ]
    , valid "ModusPonens" ( [], FTrue ) [ NTrueIntro, NDischarge FTrue 0, NModusPonens 1 0 ]
    , valid "AndIntro" ( [], FAnd FTrue (FEq two two) ) conjunction
    , valid "AndLeft" ( [], FTrue ) (conjunction ++ [ NAndLeft 2 ])
    , valid "AndRight" ( [], FEq two two ) (conjunction ++ [ NAndRight 2 ])
    , valid "OrLeft" ( [], FOr FTrue FFalse ) [ NTrueIntro, NOrLeft FFalse 0 ]
    , valid "OrRight" ( [], FOr FFalse FTrue ) [ NTrueIntro, NOrRight FFalse 0 ]
    , valid "OrElim" ( [], FTrue ) (disjunction ++ [ NOrElim 1 2 3 ])
    , valid "NotIntro" ( [], FNot FFalse ) negateFalse
    , valid "NotElim" ( [ FFalse ], FFalse ) (negateFalse ++ [ NNotElim 2 0 ])
    , valid "ExFalso" ( [ FFalse ], FTrue ) [ NAssume FFalse, NExFalso FTrue 0 ]
    , valid "Refl" ( [], FEq two two ) [ NRefl two ]
    , valid "Sym" ( [], FEq two sum ) [ NStepTotal sum, NSym 0 ]
    , valid "Trans" ( [], fact ) [ NStepTotal sum, NRefl two, NTrans 0 1 ]
    , valid "Compute" ( [], fact ) [ NCompute 1 0 sum two ]
    , valid "StepTotal" ( [], fact ) [ NStepTotal sum ]
    , valid "StepRaw" ( [], FReach sum two ) [ NStepRaw sum ]
    , valid "Delta" ( [], fact ) [ NDelta sum ]
    , valid "EvalRefl" ( [], FReach sum sum ) [ NEvalRefl sum ]
    , valid "EvalTrans" ( [], FReach sum two ) [ NStepRaw sum, NEvalRefl two, NEvalTrans 0 1 ]
    , valid "Finish" ( [], FEval sum two ) [ NStepRaw sum, NFinish 0 ]
    , valid "Subst" ( [], FEq two two ) [ NStepTotal sum, NRefl sum, NSubst "x" template 0 1 ]
    , valid "CtorDisj" ( [ bad ], FFalse ) [ NAssume bad, NCtorDisj 0 ]
    , valid "CtorInj" ( [ pair ], FEq (EInt 1) two ) [ NAssume pair, NCtorInj 0 0 ]
    , valid "ForAllIntro" ( [], FForAll x template ) [ NRefl (EVar "x"), NForAllIntro x 0 ]
    , valid "ForAllElim" ( [], FEq two two ) [ NRefl (EVar "x"), NForAllIntro x 0, NForAllElim two 1 ]
    , valid "ExistsIntro" ( [], FExists x template ) [ NRefl two, NExistsIntro two x template 0 ]
    , valid "Induct" ( [], FForAll m FTrue ) [ NTrueIntro, NInduct "Maybe" m FTrue branches [ 0, 0 ] ]
    , valid "NatInduct" ( [], natural ) [ NTrueIntro, NNatInduct "x" FTrue 0 0 ]
    , valid "BoolCases" ( [], FTrue ) [ NTrueIntro, NBoolCases (EBool True) 0 0 ]
    , valid "IntAxiom" ( [], FEq (EPrim PAdd [ two, EInt 0 ]) two ) [ NIntAxiom (AxAddZeroRight two) ]
    , invalid "ModusPonens needs its antecedent" [ NTrueIntro, NDischarge FFalse 0, NModusPonens 1 0 ]
    , invalid "OrElim needs both branches" (disjunction ++ [ NOrElim 1 2 2 ])
    , invalid "NotIntro must discharge the right formula" [ NAssume FFalse, NDischarge FFalse 0, NNotIntro FTrue 1 ]
    , invalid "NotElim needs a matching premise" (negateFalse ++ [ NTrueIntro, NNotElim 2 3 ])
    , invalid "ExFalso needs false" [ NTrueIntro, NExFalso FFalse 0 ]
    , invalid "Trans needs a common endpoint" [ NRefl two, NRefl (EInt 1), NTrans 0 1 ]
    , invalid "EvalTrans needs a common endpoint" [ NEvalRefl sum, NEvalRefl two, NEvalTrans 0 1 ]
    , invalid "Finish must reach a value" [ NEvalRefl sum, NFinish 0 ]
    , invalid "Subst needs a matching template" [ NStepTotal sum, NTrueIntro, NSubst "x" template 0 1 ]
    , invalid "CtorDisj needs distinct heads" [ NRefl two, NCtorDisj 0 ]
    , invalid "CtorInj needs an existing field" [ NAssume pair, NCtorInj 1 0 ]
    , invalid "ForAllIntro must not generalize an assumption" [ NAssume template, NForAllIntro x 0 ]
    , invalid "ForAllElim needs a total witness" [ NTrueIntro, NForAllIntro x 0, NForAllElim (EPrim PModBy [ EInt 0, two ]) 1 ]
    , invalid "ExistsIntro needs the witness instance" [ NTrueIntro, NExistsIntro two x template 0 ]
    , invalid "Induct needs the whole constructor family" [ NTrueIntro, NInduct "Maybe" m FTrue [] [] ]
    , invalid "NatInduct needs a successor proof" [ NTrueIntro, NRefl two, NNatInduct "x" FTrue 0 1 ]
    , invalid "BoolCases needs equal conclusions" [ NTrueIntro, NRefl two, NBoolCases (EBool True) 0 1 ]
    , invalid "BoolCases needs a Boolean" [ NTrueIntro, NBoolCases two 0 0 ]
    , invalid "Compute rejects a negative bound" [ NCompute -1 0 two two ]
    , invalid "Compute rejects an excessive bound" [ NCompute 0 5000000 two two ]
    ]


suite : Test
suite =
    describe "Primitive proof judgments" <|
        cases judgment
            ++ [ inspection
               , nativeInstances
               , polymorphicSoundness
               , test "Arity rejects extra premises" <|
                    \_ ->
                        Spec.replaySteps env [ ( RTrueIntro, [] ), ( RTrueIntro, [ 0 ] ) ]
                            |> Expect.equal Nothing
               , test "Step rejects a proof from another program" <|
                    \_ ->
                        let
                            core =
                                Elm.preludeProgram

                            other =
                                Elm.addFunc { name = "Other.zero", params = [], body = EInt 0, isTotal = False }
                                    { core | signatures = Dict.singleton "Other.zero" Typing.int }
                        in
                        Spec.prepare other
                            |> Result.map (\checked -> Spec.step env RTrueIntro [] |> Maybe.andThen (\t -> Spec.step checked RAndIntro [ t, t ]))
                            |> Expect.equal (Ok Nothing)
               , test "Step enforces the formula depth budget" <|
                    \_ ->
                        let
                            nested =
                                List.range 0 512 |> List.map (\i -> ( RAndIntro, [ i, i ] ))
                        in
                        Spec.replaySteps env (( RTrueIntro, [] ) :: nested)
                            |> Expect.equal Nothing
               , test "An open assumption cannot close the requested goal" <|
                    \_ ->
                        Spec.prove env FFalse [ ( RAssume FFalse, [] ) ]
                            |> Expect.equal Nothing
               ]


{-| Check policy, closing a reflexive theorem, and specializing a common
strict argument independently. The witness need not be total on that path.
-}
inspection : Test
inspection =
    let
        js =
            Elm.preludeFor Num.JavaScript

        plus operand =
            EPrim PAdd [ operand, EInt 1 ]

        add =
            { name = "M.add1", params = [ "x" ], body = plus (EVar "x"), isTotal = True }

        program =
            Elm.addFunc add { js | signatures = Dict.insert add.name (Typing.arrow Typing.int Typing.int) js.signatures }

        x =
            Elm.Binder "x" Typing.int

        b =
            Elm.Binder "b" Typing.bool

        n =
            Elm.Binder "n" Typing.int

        call =
            EApp (EGlobal add.name)

        inline =
            EApp (ELam "x" (plus (EVar "x")))

        common =
            EApp (EGlobal "Basics.identity")

        check prepared ( name, expected, term ) =
            test name <|
                \_ ->
                    let
                        verify expectedClosure expression nodes =
                            let
                                goal =
                                    FForAll n (FForAll b (FEq expression expression))

                                end =
                                    List.length nodes

                                cert =
                                    { goal = goal, nodes = nodes ++ [ NForAllIntro b (end - 1), NForAllIntro n end ] }

                                closed =
                                    Check.foldNodes prepared Array.empty cert.nodes
                                        |> Maybe.andThen (Array.get (end + 1))
                                        |> Maybe.map (Spec.closed goal)
                            in
                            Expect.equal ( expectedClosure, expected, expected )
                                ( closed, Check.accept prepared goal cert, Check.replayAccept prepared goal cert )
                    in
                    Expect.all
                        [ \_ -> Expect.equal expected (Elm.safeArithmetic program term)
                        , \_ -> verify (Just expected) term [ NRefl term ]
                        , \_ ->
                            -- The strict witness is checked during elimination.
                            -- A rejected substitution never produces a final theorem.
                            verify
                                (if expected then
                                    Just True

                                 else
                                    Nothing
                                )
                                (common term)
                                [ NRefl (common (EVar "x")), NForAllIntro x 0, NForAllElim term 1 ]
                        ]
                        ()

        partial =
            EPrim PModBy [ EVar "n", EInt 1 ]

        narrow v =
            EPrim PIntDiv [ v, EInt 1 ]

        choice other k =
            EIf (EVar "b") other (EInt k)

        largest =
            Elm.safeMax

        blocked =
            choice partial largest

        small =
            choice (narrow partial) (largest - 1)

        risky =
            plus (EVar "n")

        bounded =
            plus (narrow (EVar "n"))

        ignored =
            EApp (ELam "unused" (EInt 0))

        record e =
            EAccess (ERecord [ ( "keep", EInt 0 ), ( "drop", e ) ]) "keep"

        payload e =
            ECase (ECtor "Just" [ e ]) [ ( Elm.PWild, EInt 0 ) ]

        frames =
            [ ( "bare", identity )
            , ( "argument", ignored )
            , ( "let", \e -> ELet "unused" Nothing e (EInt 0) )
            , ( "record", record )
            , ( "constructor", payload )
            , ( "nested", ignored >> record )
            ]

        under ( label, safe, value ) =
            List.map (\( frame, wrap ) -> ( label ++ " in " ++ frame, safe, wrap value )) frames

        subjects =
            List.concatMap under
                [ ( "Blocked call", False, call blocked )
                , ( "Bounded call", True, call small )
                , ( "Total alternative", False, call (choice (EInt 0) largest) )
                , ( "Inline call", False, inline blocked )
                , ( "Bounded inline call", True, inline small )
                , ( "Total strict operand", False, risky )
                , ( "Bounded strict operand", True, bounded )
                ]
                ++ [ ( "Dead arm", True, EIf (EBool True) (EInt 0) (call blocked) )
                   , ( "Short circuit", True, EIf (EPrim PAnd [ EBool False, EPrim PEq [ call blocked, EInt 0 ] ]) (EInt 1) (EInt 0) )
                   , ( "Unused closure", True, ignored (ELam "x" (plus (EVar "x"))) )
                   , ( "Parent overflows after a safe child", False, inline (call small) )
                   , ( "Narrow result with risky dividend", False, plus (narrow risky) )
                   , ( "Narrow result with risky divisor", False, plus (EPrim PIntDiv [ EInt 1, risky ]) )
                   ]
    in
    case Spec.prepare program of
        Ok prepared ->
            describe "Strict arithmetic" (List.map (check prepared) subjects)

        Err errors ->
            test "Typed arithmetic environment" (\_ -> Expect.fail (String.join "\n" errors))


agreement : Bool -> Elm.Program -> Formula -> List CertNode -> Expect.Expectation
agreement expected raw goal nodes =
    agreementPrepared expected (Spec.prepare raw) goal nodes


agreementPrepared : Bool -> Result (List String) Spec.Environment -> Formula -> List CertNode -> Expect.Expectation
agreementPrepared expected prepared goal nodes =
    case prepared of
        Err errors ->
            Expect.fail (String.join "\n" errors)

        Ok prog ->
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


nativeInstances : Test
nativeInstances =
    let
        native =
            Elm.preludeFor Num.EcoNative

        x =
            EVar "x"

        number =
            Elm.Restricted Elm.Numeric "n"

        product =
            EPrim PMul [ EInt 4294967296, EInt 4294967296 ]

        zero =
            EInt 0

        plus v =
            EPrim PAdd [ x, v ]

        alias =
            { name = "M.offset", params = [], body = product, isTotal = True }

        program =
            Elm.addFunc alias { native | signatures = Dict.singleton alias.name number }

        verify label expected sort left right nodes =
            test label <|
                \_ ->
                    let
                        quantified =
                            Elm.Binder "x" sort
                    in
                    agreement expected
                        program
                        (FForAll quantified (FEq left right))
                        (nodes ++ [ NForAllIntro quantified (List.length nodes - 1) ])

        checked name left right nodes =
            [ verify (name ++ " works for Int") True Typing.int left right nodes
            , verify (name ++ " cannot generalize over number") False number left right nodes
            ]

        substitute name left steps =
            checked name
                (plus zero)
                (plus left)
                [ NCompute steps 0 left zero
                , NSym 0
                , NRefl (plus zero)
                , NSubst "v" (FEq (plus zero) (plus (EVar "v"))) 1 2
                ]

        pair v =
            ECtor "Pair" [ plus zero, v ]

        pairInt v =
            ECtor "Pair" [ plus zero, EPrim PIntDiv [ v, EInt 1 ] ]

        dropped =
            EIf (EBool True) product x

        boolEq e =
            EPrim PEq [ e, zero ]

        evalVerified label expected sort =
            test label <|
                \_ ->
                    let
                        quantified =
                            Elm.Binder "x" sort
                    in
                    agreement expected
                        program
                        (FForAll quantified (FEval dropped zero))
                        [ NStepRaw dropped
                        , NStepRaw product
                        , NEvalTrans 0 1
                        , NFinish 2
                        , NForAllIntro quantified 3
                        ]

        boolSubst label expected sort =
            test label <|
                \_ ->
                    let
                        quantified =
                            Elm.Binder "x" sort
                    in
                    agreement expected
                        program
                        (FForAll quantified (FEq (boolEq dropped) (EBool True)))
                        [ NStepTotal (boolEq product)
                        , NStepTotal (boolEq zero)
                        , NTrans 0 1
                        , NStepTotal (boolEq dropped)
                        , NSubst "v" (FEq (boolEq dropped) (EVar "v")) 2 3
                        , NForAllIntro quantified 4
                        ]

        preQuantifiedMp =
            test "ModusPonens cannot smuggle wrapped equality into a pre-quantified number theorem" <|
                \_ ->
                    let
                        quantified =
                            Elm.Binder "x" number

                        ante =
                            FEq (boolEq product) (EBool True)

                        target =
                            FForAll quantified (FEq (boolEq dropped) (EBool True))
                    in
                    agreement False
                        program
                        target
                        [ NAssume ante
                        , NStepTotal (boolEq dropped)
                        , NTrans 1 0
                        , NForAllIntro quantified 2
                        , NDischarge ante 3
                        , NStepTotal (boolEq product)
                        , NStepTotal (boolEq zero)
                        , NTrans 5 6
                        , NModusPonens 4 7
                        ]

        constGlobal =
            test "Closed polymorphic numeric constant cannot rely on native wrapping" <|
                \_ ->
                    agreement False
                        program
                        (FEq (EGlobal alias.name) zero)
                        [ NDelta (EGlobal alias.name)
                        , NStepTotal product
                        , NTrans 0 1
                        ]

        antisymCheck label expected sort =
            test label <|
                \_ ->
                    let
                        ( bx, by ) =
                            ( Elm.Binder "x" sort, Elm.Binder "y" sort )

                        ( vx, vy ) =
                            ( EVar "x", EVar "y" )

                        goal =
                            FForAll bx (FForAll by (FImplies (FAnd (FEq (EPrim PLe [ vx, vy ]) (EBool True)) (FEq (EPrim PLe [ vy, vx ]) (EBool True))) (FEq vx vy)))
                    in
                    agreement expected
                        Elm.preludeProgram
                        goal
                        [ NIntAxiom (AxLeAntisym vx vy)
                        , NForAllIntro by 0
                        , NForAllIntro bx 1
                        ]

        eqBoolCheck label expected sort =
            test label <|
                \_ ->
                    let
                        ( bx, by ) =
                            ( Elm.Binder "x" sort, Elm.Binder "y" sort )

                        ( vx, vy ) =
                            ( EVar "x", EVar "y" )

                        goal =
                            FForAll bx (FForAll by (FImplies (FEq (EPrim PEq [ vx, vy ]) (EBool True)) (FEq vx vy)))
                    in
                    agreement expected
                        Elm.preludeProgram
                        goal
                        [ NIntAxiom (AxEqBoolTrue vx vy)
                        , NForAllIntro by 0
                        , NForAllIntro bx 1
                        ]
    in
    describe "Native folding preserves the domain of the arithmetic" <|
        List.concat
            [ checked "Total step" (plus product) (plus zero) [ NStepTotal (plus product) ]
            , checked "Delta step" (plus product) (plus zero) [ NDelta (plus product) ]
            , checked "Dropped branch transitivity" dropped zero [ NStepTotal dropped, NStepTotal product, NTrans 0 1 ]
            , substitute "Closed equality" product 1
            , substitute "Unfolded constant" (EGlobal alias.name) 2
            , [ evalVerified "Dropped branch evaluation works for Int" True Typing.int
              , evalVerified "Dropped branch evaluation cannot generalize over number" False number
              , boolSubst "Boolean substitution works for Int" True Typing.int
              , boolSubst "Boolean substitution cannot generalize over number" False number
              , preQuantifiedMp
              , constGlobal
              , verify "Bounded arithmetic remains generic" True number (plus (EPrim PMul [ EInt 20, EInt 2 ])) (plus (EInt 40)) [ NStepTotal (plus (EPrim PMul [ EInt 20, EInt 2 ])) ]
              , verify "Unrelated components retain independent numeric domains" True number (pairInt product) (pairInt zero) [ NStepTotal (pairInt product) ]
              , verify "Unconstrained numeric component cannot wrap polymorphically" False number (pair product) (pair zero) [ NStepTotal (pair product) ]
              , verify "Selecting the other branch does not evaluate the product" True number (EIf (EBool True) (plus zero) (plus product)) (plus zero) [ NStepTotal (EIf (EBool True) (plus zero) (plus product)) ]
              , verify "Reflexivity does not evaluate a product" True number (plus product) (plus product) [ NRefl (plus product) ]
              , antisymCheck "AxLeAntisym holds for Int" True Typing.int
              , antisymCheck "AxLeAntisym holds for String" True (Typing.atom "String")
              , antisymCheck "AxLeAntisym rejects polymorphic comparable" False (Elm.Restricted Elm.Ordered "c")
              , antisymCheck "AxLeAntisym rejects polymorphic number" False number
              , eqBoolCheck "AxEqBoolTrue holds for Int" True Typing.int
              , eqBoolCheck "AxEqBoolTrue rejects polymorphic equatable" False (Elm.Restricted Elm.Equality "e")
              ]
            ]


polymorphicSoundness : Test
polymorphicSoundness =
    let
        varA =
            Elm.Generic "a"

        oneSort =
            Elm.Named "Boom.One" []

        oneCtor =
            ECtor "Boom.One" []

        oneProgram target =
            let
                base =
                    Elm.preludeFor target
            in
            Elm.addType { name = "Boom.One", ctors = [ { name = "Boom.One", arity = 0 } ] }
                { base | constructors = Dict.insert "Boom.One" oneSort base.constructors }

        bind name sort =
            Elm.Binder name sort

        polyClaim =
            FForAll (bind "w" varA) (FEq (EVar "x") (EVar "w"))

        -- C022: 16-node False via polymorphic RForAllElim with non-empty t.context
        c022Nodes =
            [ NAssume polyClaim
            , NForAllElim (EVar "y") 0
            , NForAllElim (EVar "z") 0
            , NSym 1
            , NTrans 3 2
            , NDischarge polyClaim 4
            , NForAllIntro (bind "x" varA) 5
            , NForAllElim oneCtor 6
            , NRefl oneCtor
            , NInduct "Boom.One" (bind "w" oneSort) (FEq oneCtor (EVar "w")) [ ( "Boom.One", [] ) ] [ 8 ]
            , NModusPonens 7 9
            , NForAllIntro (bind "y" Typing.bool) 10
            , NForAllIntro (bind "z" Typing.bool) 11
            , NForAllElim (EBool False) 12
            , NForAllElim (EBool True) 13
            , NCtorDisj 14
            ]

        -- C023: 19-node False via NDischarge FTrue + NModusPonens + NForAllIntro releasing rigid context vars
        c023Nodes =
            [ NAssume polyClaim
            , NForAllElim (EVar "y") 0
            , NForAllElim (EVar "z") 0
            , NSym 1
            , NTrans 3 2
            , NDischarge polyClaim 4
            , NForAllIntro (bind "x" varA) 5
            , NTrueIntro
            , NDischarge FTrue 6
            , NModusPonens 8 7
            , NForAllIntro (bind "y" Typing.bool) 9
            , NForAllIntro (bind "z" Typing.bool) 10
            , NForAllElim (EBool False) 11
            , NForAllElim (EBool True) 12
            , NForAllElim oneCtor 13
            , NRefl oneCtor
            , NInduct "Boom.One" (bind "w" oneSort) (FEq oneCtor (EVar "w")) [ ( "Boom.One", [] ) ] [ 15 ]
            , NModusPonens 14 16
            , NCtorDisj 17
            ]

        -- C023 NInduct-only: tie xs y = 0 cannot decouple list element type from free context var
        inductProgram target =
            let
                base =
                    Elm.preludeFor target

                tieDecl =
                    { name = "Exploit.tie", params = [ "xs", "y" ], body = EInt 0, isTotal = True }

                tieSort =
                    Typing.arrow (Elm.Named "List" [ varA ]) (Typing.arrow varA Typing.int)
            in
            Elm.addFunc tieDecl { base | signatures = Dict.insert tieDecl.name tieSort base.signatures }

        tieGoal =
            FForAll (bind "xs" (Elm.Named "List" [ varA ]))
                (FExists (bind "y" varA) (FEq (EApp (EApp (EGlobal "Exploit.tie") (EVar "xs")) (EVar "y")) (EInt 0)))

        inductNodes =
            let
                exBody =
                    FEq (EApp (EApp (EGlobal "Exploit.tie") (EVar "xs")) (EVar "y")) (EInt 0)

                nilCall =
                    EApp (EApp (EGlobal "Exploit.tie") (ECtor "[]" [])) (EVar "z")

                consCall =
                    EApp (EApp (EGlobal "Exploit.tie") (ECtor "::" [ EVar "h", EVar "t" ])) (EVar "h")
            in
            [ NCompute 1 0 nilCall (EInt 0)
            , NExistsIntro (EVar "z") (bind "y" varA) (FEq (EApp (EApp (EGlobal "Exploit.tie") (ECtor "[]" [])) (EVar "y")) (EInt 0)) 0
            , NCompute 1 0 consCall (EInt 0)
            , NExistsIntro (EVar "h") (bind "y" varA) (FEq (EApp (EApp (EGlobal "Exploit.tie") (ECtor "::" [ EVar "h", EVar "t" ])) (EVar "y")) (EInt 0)) 2
            , NInduct "List" (bind "xs" (Elm.Named "List" [ varA ])) (FExists (bind "y" varA) exBody) [ ( "[]", [] ), ( "::", [ "h", "t" ] ) ] [ 1, 3 ]
            , NForAllIntro (bind "z" Typing.int) 4
            , NForAllElim (EInt 0) 5
            ]

        -- C025: RTrans and REvalTrans must unify outer endpoints across a polymorphic middle term
        nothing =
            ECtor "Nothing" []

        maybeInt =
            EApp (EApp (EGlobal "Maybe.map") (ELam "n" (EPrim PIntDiv [ EVar "n", EInt 1 ]))) nothing

        maybeBool =
            EApp (EApp (EGlobal "Maybe.map") (EGlobal "Basics.not")) nothing

        targets =
            [ ( "exact", Num.Exact ), ( "js", Num.JavaScript ), ( "eco-native", Num.EcoNative ) ]

        -- C031: $Set / $Dict comparability on non-comparable Bool keys across all targets
        setBoolSort =
            Elm.Named "Set.Set" [ Typing.bool ]

        dictBoolSort =
            Elm.Named "Dict.Dict" [ Typing.bool, Typing.int ]

        setEmpty =
            ECtor "$Set" [ ECtor "[]" [] ]

        setBool =
            ECtor "$Set" [ ECtor "::" [ EBool True, ECtor "[]" [] ] ]

        dictEmpty =
            ECtor "$Dict" [ ECtor "[]" [] ]

        dictBool =
            ECtor "$Dict" [ ECtor "::" [ ECtor "Pair" [ EBool True, EInt 1 ], ECtor "[]" [] ] ]

        c031Program target =
            let
                base =
                    Elm.preludeFor target

                sameSet =
                    { name = "Forge.sameSet", params = [ "a", "b" ], body = EPrim PEq [ EVar "a", EVar "b" ], isTotal = True }

                sameDict =
                    { name = "Forge.sameDict", params = [ "a", "b" ], body = EPrim PEq [ EVar "a", EVar "b" ], isTotal = True }
            in
            Elm.addFunc sameSet (Elm.addFunc sameDict base)
                |> (\p ->
                        { p
                            | signatures =
                                p.signatures
                                    |> Dict.insert sameSet.name (Typing.arrow setBoolSort (Typing.arrow setBoolSort Typing.bool))
                                    |> Dict.insert sameDict.name (Typing.arrow dictBoolSort (Typing.arrow dictBoolSort Typing.bool))
                        }
                   )

        c031SetGoal =
            FExists (bind "a" setBoolSort) (FExists (bind "b" setBoolSort) (FEq (EApp (EApp (EGlobal "Forge.sameSet") (EVar "a")) (EVar "b")) (EBool False)))

        c031SetNodes =
            [ NCompute 20 0 (EApp (EApp (EGlobal "Forge.sameSet") setEmpty) setBool) (EBool False)
            , NExistsIntro setBool (bind "b" setBoolSort) (FEq (EApp (EApp (EGlobal "Forge.sameSet") setEmpty) (EVar "b")) (EBool False)) 0
            , NExistsIntro setEmpty (bind "a" setBoolSort) (FExists (bind "b" setBoolSort) (FEq (EApp (EApp (EGlobal "Forge.sameSet") (EVar "a")) (EVar "b")) (EBool False))) 1
            ]

        c031DictGoal =
            FExists (bind "a" dictBoolSort) (FExists (bind "b" dictBoolSort) (FEq (EApp (EApp (EGlobal "Forge.sameDict") (EVar "a")) (EVar "b")) (EBool False)))

        c031DictNodes =
            [ NCompute 20 0 (EApp (EApp (EGlobal "Forge.sameDict") dictEmpty) dictBool) (EBool False)
            , NExistsIntro dictBool (bind "b" dictBoolSort) (FEq (EApp (EApp (EGlobal "Forge.sameDict") dictEmpty) (EVar "b")) (EBool False)) 0
            , NExistsIntro dictEmpty (bind "a" dictBoolSort) (FExists (bind "b" dictBoolSort) (FEq (EApp (EApp (EGlobal "Forge.sameDict") (EVar "a")) (EVar "b")) (EBool False))) 1
            ]

        -- C038: polymorphic FEq erasure across RCtorInj AND RStepTotal/RTrans/RSubst
        c038Program target =
            let
                base =
                    Elm.preludeFor target

                sameType =
                    Elm.Named "Same.Same" [ varA ]

                fnSort =
                    Typing.arrow varA (Typing.arrow varA varA)

                sameCtorSort =
                    Typing.arrow varA (Typing.arrow fnSort sameType)

                firstDecl =
                    { name = "Same.first", params = [ "x", "y" ], body = EVar "x", isTotal = True }

                secondDecl =
                    { name = "Same.second", params = [ "x", "y" ], body = EVar "y", isTotal = True }

                unwrapDecl =
                    { name = "Same.unwrap", params = [ "s" ], body = ECase (EVar "s") [ ( Elm.PCtor "Same.Same" [ Elm.PWild, Elm.PVar "fn" ], EVar "fn" ) ], isTotal = True }
            in
            Elm.addType { name = "Same.Same", ctors = [ { name = "Same.Same", arity = 2 } ] } base
                |> Elm.addFunc firstDecl
                |> Elm.addFunc secondDecl
                |> Elm.addFunc unwrapDecl
                |> (\p ->
                        { p
                            | constructors = Dict.insert "Same.Same" sameCtorSort p.constructors
                            , signatures =
                                p.signatures
                                    |> Dict.insert firstDecl.name fnSort
                                    |> Dict.insert secondDecl.name fnSort
                                    |> Dict.insert unwrapDecl.name (Typing.arrow sameType fnSort)
                        }
                   )

        sameFirst =
            ECtor "Same.Same" [ Elm.EUnit, EGlobal "Same.first" ]

        sameSecond =
            ECtor "Same.Same" [ Elm.EUnit, EGlobal "Same.second" ]

        sameHyp =
            FEq sameFirst sameSecond

        appArgs fn a b =
            EApp (EApp fn a) b

        c038InjNodes a b =
            [ NAssume sameHyp
            , NCtorInj 1 0
            , NRefl (appArgs (EGlobal "Same.first") a b)
            , NSubst "f" (FEq (appArgs (EGlobal "Same.first") a b) (appArgs (EVar "f") a b)) 1 2
            , NDischarge sameHyp 3
            ]

        c038UnwrapNodes a b =
            let
                unwrapOf x =
                    EApp (EGlobal "Same.unwrap") x
            in
            [ NAssume sameHyp
            , NRefl (unwrapOf sameFirst)
            , NSubst "s" (FEq (unwrapOf sameFirst) (unwrapOf (EVar "s"))) 0 1
            , NCompute 5 0 (unwrapOf sameFirst) (EGlobal "Same.first")
            , NCompute 5 0 (unwrapOf sameSecond) (EGlobal "Same.second")
            , NSym 3
            , NTrans 5 2
            , NTrans 6 4
            , NRefl (appArgs (EGlobal "Same.first") a b)
            , NSubst "f" (FEq (appArgs (EGlobal "Same.first") a b) (appArgs (EVar "f") a b)) 7 8
            , NDischarge sameHyp 9
            ]

        -- C040: O(1) unequal 65k-node Both DAGs and cumulative replay work budget
        c040Dag unequal reps =
            let
                build start =
                    let
                        step k ( rev, a, b ) =
                            let
                                na = start + 2 + 2 * k
                                nb = na + 1
                            in
                            ( NAndIntro b a :: NAndIntro a b :: rev, na, nb )

                        ( revNodes, aEnd, bEnd ) =
                            List.foldl step ( [ NOrLeft FFalse start, NTrueIntro ], start, start + 1 ) (List.range 0 13)
                    in
                    ( List.reverse revNodes, aEnd, bEnd )

                ( tree1, a1, b1 ) =
                    build 0

                ( tree2, a2, _ ) =
                    build (List.length tree1)

                pairNode =
                    if unequal then NAndIntro a1 b1 else NAndIntro a1 a2
            in
            tree1 ++ tree2 ++ List.repeat reps pairNode ++ [ NTrueIntro ]
    in
    describe "Polymorphic context & transitivity soundness" <|
        List.concatMap
            (\( label, target ) ->
                let
                    oneEnv = Spec.prepare (oneProgram target)
                    inductEnv = Spec.prepare (inductProgram target)
                    c031Env = Spec.prepare (c031Program target)
                    c038Env = Spec.prepare (c038Program target)
                in
                [ test ("C022 polymorphic ForAllElim with rigid context rejected on " ++ label) <|
                    \_ -> agreementPrepared False oneEnv FFalse c022Nodes
                , test ("C023 Discharge+MP rigid context decoupling rejected on " ++ label) <|
                    \_ -> agreementPrepared False oneEnv FFalse c023Nodes
                , test ("C023 NInduct rigid context decoupling rejected on " ++ label) <|
                    \_ -> agreementPrepared False inductEnv tieGoal inductNodes
                , test ("C031 non-comparable $Set Bool witness rejected on " ++ label) <|
                    \_ -> agreementPrepared False c031Env c031SetGoal c031SetNodes
                , test ("C031 non-comparable $Dict Bool witness rejected on " ++ label) <|
                    \_ -> agreementPrepared False c031Env c031DictGoal c031DictNodes
                , test ("C038 RCtorInj+RSubst cannot widen Unit equality to Int on " ++ label) <|
                    \_ -> agreementPrepared False c038Env (FImplies sameHyp (FEq (appArgs (EGlobal "Same.first") (EInt 0) (EInt 1)) (appArgs (EGlobal "Same.second") (EInt 0) (EInt 1)))) (c038InjNodes (EInt 0) (EInt 1))
                , test ("C038 RStepTotal unwrap+RTrans+RSubst cannot widen Unit equality to Int on " ++ label) <|
                    \_ -> agreementPrepared False c038Env (FImplies sameHyp (FEq (appArgs (EGlobal "Same.first") (EInt 0) (EInt 1)) (appArgs (EGlobal "Same.second") (EInt 0) (EInt 1)))) (c038UnwrapNodes (EInt 0) (EInt 1))
                , test ("C038 RStepTotal unwrap+RTrans+RSubst preserves valid Unit instantiation on " ++ label) <|
                    \_ -> agreementPrepared True c038Env (FImplies sameHyp (FEq (appArgs (EGlobal "Same.first") Elm.EUnit Elm.EUnit) (appArgs (EGlobal "Same.second") Elm.EUnit Elm.EUnit))) (c038UnwrapNodes Elm.EUnit Elm.EUnit)
                ]
            )
            targets
            ++ [ test "C025 RTrans rejects mismatched outer endpoints via closed Nothing" <|
                    \_ ->
                        let
                            t1 =
                                Check.foldNodes env Array.empty [ NCompute 2 0 maybeInt nothing ]
                                    |> Maybe.andThen (Array.get 0)

                            t2 =
                                Check.foldNodes env Array.empty [ NCompute 2 0 maybeBool nothing, NSym 0 ]
                                    |> Maybe.andThen (Array.get 1)
                        in
                        Maybe.map2 (\a b -> Spec.step env RTrans [ a, b ]) t1 t2
                            |> Expect.equal (Just Nothing)
               , test "C025 REvalTrans rejects mismatched outer endpoints via closed Nothing" <|
                    \_ ->
                        let
                            t1 =
                                Spec.step env (RStepRaw (EIf (EBool True) nothing (ECtor "Just" [ EInt 1 ]))) []

                            t2 =
                                Spec.step env (RAssume (FReach nothing (ECtor "Just" [ EBool True ]))) []
                        in
                        Maybe.map2 (\a b -> Spec.step env REvalTrans [ a, b ]) t1 t2
                            |> Expect.equal (Just Nothing)
               , test "C040 distinct 65k-node Both DAGs reject rapidly without structural walk" <|
                    \_ -> agreementPrepared False (Ok env) FTrue (c040Dag True 200)
               , test "C040 repeated equal 65k-node Both DAGs trip the cumulative replay budget" <|
                    \_ ->
                        let
                            cert =
                                { goal = FTrue, nodes = c040Dag False 25 }
                        in
                        Expect.equal ( False, Nothing )
                            ( Check.accept env FTrue cert
                            , Check.expandToSpec env cert |> Maybe.andThen (Spec.prove env FTrue)
                            )
               ]
