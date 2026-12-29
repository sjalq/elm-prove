module Prover.Self exposing (acceptSignature, requirements)

{-| Statements required by the bootstrap check. Construct these independently
of the proof declarations, their annotations, the checker implementation and
the certificates. Only the ordinary LCF validator can supply their proofs.
-}

import Prover.Elm exposing (Binder, Expr(..), Pattern(..), PrimOp(..), Sort(..))
import Prover.Spec exposing (Formula(..))
import Prover.Typing exposing (arrow, atom, bool, int)


list : Sort -> Sort
list item =
    Named "List" [ item ]


array : Sort -> Sort
array item =
    Named "Array.Array" [ item ]


maybe : Sort -> Sort
maybe item =
    Named "Maybe" [ item ]


record : List ( String, Sort ) -> Sort
record fields =
    Fields Nothing (List.sortBy Tuple.first fields)


string : Sort
string =
    atom "String"


expression : Sort
expression =
    atom "Prover.Elm.Expr"


formula : Sort
formula =
    atom "Prover.Spec.Formula"


node : Sort
node =
    atom "Prover.Check.CertNode"


theorem : Sort
theorem =
    atom "Prover.Spec.Theorem"


environment : Sort
environment =
    atom "Prover.Spec.Environment"


certificate : Sort
certificate =
    record [ ( "goal", formula ), ( "nodes", list node ) ]


acceptSignature : Sort
acceptSignature =
    arrow environment (arrow formula (arrow certificate bool))


program : Sort
program =
    let
        table item =
            Named "Dict.Dict" [ string, item ]

        ctor =
            record [ ( "name", string ), ( "arity", int ) ]

        decl =
            record [ ( "name", string ), ( "ctors", list ctor ) ]

        func =
            record [ ( "name", string ), ( "params", list string ), ( "body", expression ), ( "isTotal", bool ) ]

        signatures =
            table (atom "Prover.Elm.Sort")
    in
    record [ ( "target", atom "Prover.Numeric.Target" ), ( "types", table decl ), ( "funcs", table func ), ( "signatures", signatures ), ( "constructors", signatures ) ]


all : List ( String, Sort ) -> Formula -> Formula
all params body =
    List.foldr (\( name, sort ) -> FForAll (Binder name sort)) body params


call : String -> List Expr -> Expr
call name =
    List.foldl (\arg fn -> EApp fn arg) (EGlobal name)


check : String -> List Expr -> Expr
check name =
    call ("Prover.Check." ++ name)


spec : String -> List Expr -> Expr
spec name =
    call ("Prover.Spec." ++ name)


requirements : List ( String, Formula )
requirements =
    let
        qualify name ( short, goal ) =
            ( name ++ "." ++ short, goal )
    in
    List.map (qualify "CheckProof") (checkerRequirements ++ nodeRequirements ++ reductionRequirements)
        ++ List.map (qualify "ElmProof") semanticsRequirements


nil : Expr
nil =
    ECtor "[]" []


items : List Expr -> Expr
items =
    List.foldr (\x xs -> ECtor "::" [ x, xs ]) nil


just : Expr -> Expr
just value =
    ECtor "Just" [ value ]


nothing : Expr
nothing =
    ECtor "Nothing" []


maybeCase : Expr -> Pattern -> Expr -> Expr
maybeCase value pat body =
    ECase value [ ( PCtor "Nothing" [], nothing ), ( PCtor "Just" [ pat ], body ) ]


checkerRequirements : List ( String, Formula )
checkerRequirements =
    let
        p =
            EVar "prog"

        g =
            EVar "goal"

        c =
            EVar "cert"

        t =
            EVar "table"

        i =
            EVar "i"

        h =
            EVar "theorem"

        n =
            EVar "node"

        ns =
            EVar "nodes"

        state =
            EVar "state"

        fuel =
            EVar "fuel"

        e =
            EVar "expr"

        step =
            Named "Pair" [ atom "Prover.Spec.Rule", list int ]

        trace =
            record [ ( "indices", array int ), ( "next", int ), ( "reversed", list step ) ]

        prog =
            ( "prog", environment )

        table =
            ( "table", array theorem )

        args =
            [ p, g, c ]

        params =
            [ prog, ( "goal", formula ), ( "cert", certificate ) ]

        accepted =
            check "accept" args

        expanded =
            check "expandToSpec" [ p, c ]

        primitive =
            call "Maybe.withDefault" [ ECtor "[]" [], expanded ]

        derived =
            spec "derives" [ p, g, primitive ]

        mismatch =
            EPrim PNot [ EPrim PEq [ EAccess c "goal", g ] ]

        inputs =
            [ fuel, p, e ]

        endpoint =
            ECtor "Prover.Spec.FEq" [ e, check "reduce" inputs ]

        replay =
            spec "prove" [ p, endpoint, check "reductionSteps" inputs ]

        facts a =
            check "factsOf" [ a ]

        push a b =
            call "Array.push" [ a, b ]

        indices =
            EVar "indices"

        base =
            EVar "base"

        lookup =
            ELam "i" (call "Array.get" [ i, indices ])

        stepParams =
            [ prog, ( "goal", formula ), ( "steps", list step ) ]

        steps =
            EVar "steps"

        next =
            EVar "next"

        nodeParams =
            [ prog, table, ( "node", node ) ]

        stateOf ids reversed index =
            just (ERecord [ ( "indices", ids ), ( "reversed", reversed ), ( "next", index ) ])

        select field =
            EAccess (EVar "trace") field

        extract output =
            call "Maybe.map" [ ELam "trace" (call "List.reverse" [ select "reversed" ]), output ]

        folded xs initial =
            call "List.foldl" [ check "expandStep" [ p ], initial, xs ]

        whole =
            extract (folded (EAccess c "nodes") (stateOf (EGlobal "Array.empty") nil (EInt 0)))

        added =
            EVar "added"

        resultIdx =
            EVar "resultIdx"

        invalid =
            EPrim POr
                [ EPrim PGt [ next, EInt 1048576 ]
                , EPrim PNot [ EPrim PEq [ resultIdx, EPrim PSub [ next, EInt 1 ] ] ]
                ]

        advance =
            ELet "next"
                Nothing
                (EPrim PAdd [ select "next", call "List.length" [ added ] ])
                (EIf invalid
                    nothing
                    (stateOf (push resultIdx (select "indices"))
                        (EPrim PAppend [ call "List.reverse" [ added ], select "reversed" ])
                        next
                    )
                )

        transition =
            maybeCase state
                (PVar "trace")
                (maybeCase (check "expandOneNode" [ p, select "indices", select "next", n ])
                    (PCtor "Pair" [ PVar "added", PVar "resultIdx" ])
                    advance
                )

        getIndex =
            ELam "i" (EIf (EPrim POr [ EPrim PLt [ i, EInt 0 ], EPrim PGe [ i, base ] ]) nothing (just i))

        nodeReplay =
            ELet "base"
                Nothing
                (call "Array.length" [ t ])
                (ELet "lookup"
                    Nothing
                    getIndex
                    (maybeCase (check "expandUsing" [ p, EVar "lookup", base, n ])
                        (PCtor "Pair" [ PVar "added", PWild ])
                        (spec "replayStepsLoop" [ p, added, t, nothing ])
                    )
                )

        rule =
            EVar "rule"

        premises =
            EVar "premises"

        proved =
            spec "prove" [ p, g, steps ]

        foldStatement =
            all [ prog, ( "nodes", list node ), ( "state", maybe trace ) ]
                (FEq (check "expandFold" [ p, ns, state ]) (folded ns state))
    in
    [ ( "acceptSound", all params (FImplies (FEq accepted (EBool True)) (FEq derived (EBool True))) )
    , ( "acceptDefinition", all params (FEq accepted (EIf mismatch (EBool False) derived)) )
    , ( "reduceSound"
      , all [ ( "fuel", int ), prog, ( "expr", expression ) ]
            (FEq (check "replayReduce" inputs) (EIf (call "Prover.Elm.validFuel" [ fuel ]) replay (ECtor "Nothing" [])))
      )
    , ( "reduceZero", all [ prog, ( "expr", expression ) ] (FEq (check "reduce" [ EInt 0, p, e ]) e) )
    , ( "factsOfIdentity", all [ table ] (FEq (facts t) t) )
    , ( "factsOfLength", all [ table ] (FEq (call "Array.length" [ facts t ]) (call "Array.length" [ t ])) )
    , ( "factsOfPush"
      , all [ ( "theorem", theorem ), table ]
            (FEq (facts (push h t)) (push (check "theoremFact" [ h ]) (facts t)))
      )
    , ( "factsOfGet", all [ ( "i", int ), table ] (FEq (call "Array.get" [ i, facts t ]) (call "Array.get" [ i, t ])) )
    , ( "checkNodeSound"
      , all [ prog, table, ( "node", node ) ]
            (FEq (check "checkNode" [ p, facts t, n ]) (check "replayNode" [ p, t, n ]))
      )
    , ( "foldNodesSound"
      , all [ prog, table, ( "nodes", list node ) ]
            (FEq (check "foldNodes" [ p, facts t, ns ]) (check "replayNodes" [ p, t, ns ]))
      )
    , ( "expandOneNodeSound"
      , all [ prog, ( "indices", array int ), ( "base", int ), ( "node", node ) ]
            (FEq (check "expandOneNode" [ p, indices, base, n ]) (check "expandUsing" [ p, lookup, base, n ]))
      )
    , ( "expandFoldSound", foldStatement )
    , ( "foldAt", foldStatement )
    , ( "theoremFactIdentity", all [ ( "theorem", theorem ) ] (FEq (check "theoremFact" [ h ]) h) )
    , ( "singleSound"
      , all [ ( "base", int ), ( "rule", atom "Prover.Spec.Rule" ), ( "premises", list int ) ]
            (FEq (check "single" [ base, rule, premises ])
                (just (ECtor "Pair" [ items [ ECtor "Pair" [ rule, premises ] ], base ]))
            )
      )
    , ( "replayNodeSound", all nodeParams (FEq (check "replayNode" [ p, t, n ]) nodeReplay) )
    , ( "transitionSound"
      , all [ prog, ( "node", node ), ( "state", maybe trace ) ]
            (FEq (check "expandStep" [ p, n, state ]) transition)
      )
    , ( "traceSound"
      , all [ prog, ( "nodes", list node ), ( "indices", array int ), ( "steps", list step ), ( "next", int ) ]
            (FEq (check "expandNodesLoop" [ p, ns, indices, steps, next ])
                (extract (check "expandFold" [ p, ns, stateOf indices steps next ]))
            )
      )
    , ( "expandedTrace", all [ prog, ( "cert", certificate ) ] (FEq expanded whole) )
    , ( "acceptFoldSound"
      , all params
            (FImplies (FEq accepted (EBool True))
                (FEq (spec "derives" [ p, g, call "Maybe.withDefault" [ nil, whole ] ]) (EBool True))
            )
      )
    , ( "emptyRejected", all [ prog, ( "goal", formula ) ] (FEq (spec "derives" [ p, g, nil ]) (EBool False)) )
    , ( "deriveSound"
      , all stepParams
            (FEq (spec "derives" [ p, g, steps ])
                (ECase proved [ ( PCtor "Just" [ PWild ], EBool True ), ( PCtor "Nothing" [], EBool False ) ])
            )
      )
    , ( "proveSound"
      , all stepParams
            (FEq proved
                (ECase (spec "replaySteps" [ p, steps ])
                    [ ( PCtor "Just" [ PVar "theorem" ], EIf (spec "closed" [ g, h ]) (just h) nothing )
                    , ( PCtor "Nothing" [], nothing )
                    ]
                )
            )
      )
    , ( "expansionSound"
      , all [ prog, ( "cert", certificate ) ]
            (FEq expanded (check "expandNodesLoop" [ p, EAccess c "nodes", EGlobal "Array.empty", ECtor "[]" [], EInt 0 ]))
      )
    ]


type References
    = None
    | One
    | Two
    | Three
    | Many


nodeRequirements : List ( String, Formula )
nodeRequirements =
    let
        p =
            EVar "prog"

        lookup =
            EVar "lookup"

        base =
            EVar "base"

        params =
            [ ( "prog", environment ), ( "lookup", arrow int (maybe int) ), ( "base", int ) ]

        expand tag args =
            check "expandUsing" [ p, lookup, base, ECtor ("Prover.Check.N" ++ tag) args ]

        pair rule refs =
            ECtor "Pair" [ rule, refs ]

        result rule refs =
            ECtor "Pair" [ ECtor "::" [ pair rule refs, ECtor "[]" [] ], base ]

        single rule refs =
            check "single" [ base, rule, refs ]

        premise name =
            EApp lookup (EVar name)

        sequence names =
            items (List.map EVar names)

        mapping tag fields references =
            let
                rule =
                    ECtor ("Prover.Spec.R" ++ tag) (List.map (Tuple.first >> EVar) fields)

                ints =
                    List.map (\x -> ( x, int ))

                multiple fn names =
                    let
                        mapped =
                            List.map ((++) "s") names

                        body =
                            List.foldr ELam (result rule (sequence mapped)) mapped
                    in
                    ( ints names, call fn (body :: List.map premise names) )

                ( refs, expected ) =
                    case references of
                        None ->
                            ( [], ECtor "Just" [ result rule (sequence []) ] )

                        One ->
                            ( ints [ "i" ], call "Maybe.andThen" [ ELam "si" (single rule (sequence [ "si" ])), premise "i" ] )

                        Two ->
                            multiple "Maybe.map2" [ "i", "j" ]

                        Three ->
                            multiple "Maybe.map3" [ "i", "j", "k" ]

                        Many ->
                            ( [ ( "idxs", list int ) ]
                            , call "Maybe.andThen" [ ELam "mapped" (single rule (EVar "mapped")), check "lookupAll" [ lookup, EVar "idxs" ] ]
                            )

                args =
                    fields ++ refs
            in
            ( "expand" ++ tag, all (params ++ args) (FEq (expand tag (List.map (Tuple.first >> EVar) args)) expected) )

        expr =
            ( "e", expression )

        binder =
            record [ ( "name", string ), ( "sort", atom "Prover.Elm.Sort" ) ]

        prop =
            ( "p", formula )

        left =
            EVar "left"

        right =
            EVar "right"

        operands =
            [ left, right, EVar "a", EVar "b" ]

        valid x =
            call "Prover.Elm.validFuel" [ x ]

        test =
            call "Basics.not" [ EPrim PAnd [ valid left, valid right ] ]
    in
    [ mapping "TrueIntro" [] None
    , mapping "Assume" [ prop ] None
    , mapping "Discharge" [ prop ] One
    , mapping "ModusPonens" [] Two
    , mapping "AndIntro" [] Two
    , mapping "AndLeft" [] One
    , mapping "AndRight" [] One
    , mapping "OrLeft" [ ( "q", formula ) ] One
    , mapping "OrRight" [ prop ] One
    , mapping "OrElim" [] Three
    , mapping "NotIntro" [ prop ] One
    , mapping "NotElim" [] Two
    , mapping "ExFalso" [ ( "q", formula ) ] One
    , mapping "Refl" [ expr ] None
    , mapping "Sym" [] One
    , mapping "Trans" [] Two
    , mapping "StepTotal" [ expr ] None
    , mapping "StepRaw" [ expr ] None
    , mapping "Delta" [ expr ] None
    , mapping "EvalRefl" [ expr ] None
    , mapping "EvalTrans" [] Two
    , mapping "Finish" [] One
    , mapping "Subst" [ ( "v", string ), ( "t", formula ) ] Two
    , mapping "CtorDisj" [] One
    , mapping "CtorInj" [ ( "f", int ) ] One
    , mapping "ForAllIntro" [ ( "x", binder ) ] One
    , mapping "ForAllElim" [ expr ] One
    , mapping "ExistsIntro" [ expr, ( "x", binder ), ( "b", formula ) ] One
    , mapping "Induct" [ ( "tn", string ), ( "vn", binder ), ( "b", formula ), ( "cv", list (Named "Pair" [ string, list string ]) ) ] Many
    , mapping "NatInduct" [ ( "vn", string ), ( "b", formula ) ] Two
    , mapping "BoolCases" [ ( "e", expression ) ] Two
    , mapping "IntAxiom" [ ( "ax", atom "Prover.Spec.IntAxiom" ) ] None
    , ( "expandCompute"
      , all (params ++ [ ( "left", int ), ( "right", int ), ( "a", expression ), ( "b", expression ) ])
            (FEq (expand "Compute" operands)
                (EIf test (ECtor "Nothing" []) (check "computeExpansion" (p :: base :: operands)))
            )
      )
    ]


reductionRequirements : List ( String, Formula )
reductionRequirements =
    let
        prog =
            ( "prog", environment )

        p =
            EVar "prog"

        expr =
            EVar "expr"

        fuel =
            EVar "fuel"

        inputs =
            [ fuel, p, expr ]

        params =
            [ ( "fuel", int ), prog, ( "expr", expression ) ]

        projection name pat value =
            all params
                (FEq (check name inputs)
                    (ECase (check "expandReduceChain" [ p, fuel, expr, EInt 0 ]) [ ( PCtor "Triple" pat, EVar value ) ])
                )

        pair x y =
            ECtor "Pair" [ x, y ]

        rule name args =
            ECtor ("Prover.Spec.R" ++ name) args

        remaining =
            EVar "remaining"

        zero =
            EInt 0

        one =
            EInt 1

        termination =
            all [ ( "remaining", int ), ( "acc", list (atom "Unit") ) ]
                (FImplies (FEq (EPrim PLe [ remaining, zero ]) (EBool False))
                    (FAnd (FEq (EPrim PLe [ zero, remaining ]) (EBool True))
                        (FEq (EPrim PLt [ EPrim PSub [ remaining, one ], remaining ]) (EBool True))
                    )
                )

        base =
            EVar "base"

        a =
            EVar "a"

        b =
            EVar "b"

        left =
            EVar "left"

        right =
            EVar "right"

        reject l r =
            all [ prog, ( "lookup", arrow int (maybe int) ), ( "base", int ), ( "a", expression ), ( "b", expression ) ]
                (FEq (check "expandUsing" [ p, EVar "lookup", base, ECtor "Prover.Check.NCompute" [ EInt l, EInt r, a, b ] ]) nothing)

        plus x y =
            EPrim PAdd [ x, y ]

        append x y =
            EPrim PAppend [ x, y ]

        count xs =
            call "List.length" [ xs ]

        ls =
            EVar "ls"

        rs =
            EVar "rs"

        start =
            plus base (count ls)

        refs tag names =
            pair (rule tag []) (items (List.map EVar names))

        steps =
            append ls (append rs (items [ refs "Sym" [ "ri" ], refs "Trans" [ "li", "sym" ] ]))

        combine =
            ELet "sym"
                Nothing
                (plus start (count rs))
                (ELet "last" Nothing (plus (EVar "sym") one) (just (pair steps (EVar "last"))))

        equivalent =
            call "Prover.Elm.equivalent" [ EVar "x", EVar "y" ]

        chain limit value index names inner =
            ECase (check "expandReduceChain" [ p, limit, value, index ])
                [ ( PCtor "Triple" (List.map PVar names), inner ) ]

        result =
            chain left
                a
                base
                [ "ls", "li", "x" ]
                (chain right
                    b
                    start
                    [ "rs", "ri", "y" ]
                    (EIf (call "Basics.not" [ equivalent ]) nothing combine)
                )
    in
    [ ( "ticksTerminate", termination )
    , ( "reduceStepsZero", all [ prog, ( "expr", expression ) ] (FEq (check "reductionSteps" [ zero, p, expr ]) (items [ pair (rule "Refl" [ expr ]) nil ])) )
    , ( "reduceProjection", projection "reduce" [ PWild, PWild, PVar "end" ] "end" )
    , ( "traceProjection", projection "reductionSteps" [ PVar "steps", PWild, PWild ] "steps" )
    , ( "rejectNegativeLeft", reject -1 0 )
    , ( "rejectNegativeRight", reject 0 -1 )
    , ( "computeSound"
      , all [ prog, ( "base", int ), ( "left", int ), ( "right", int ), ( "a", expression ), ( "b", expression ) ]
            (FEq (check "computeExpansion" [ p, base, left, right, a, b ]) result)
      )
    ]


semanticsRequirements : List ( String, Formula )
semanticsRequirements =
    let
        prog =
            ( "prog", program )

        p =
            EVar "prog"

        n =
            EVar "n"

        x =
            EVar "x"

        v =
            EVar "val"

        t =
            EVar "t"

        f =
            EVar "f"

        body =
            EVar "body"

        e tag args =
            ECtor ("Prover.Elm." ++ tag) args

        value tag args =
            e ("E" ++ tag) args

        elm name =
            call ("Prover.Elm." ++ name)

        boolValue b =
            value "Bool" [ b ]

        number y =
            value "Int" [ y ]

        lam =
            value "Lam" [ x, body ]

        conditional b =
            value "If" [ boolValue (EBool b), t, f ]

        app arg =
            value "App" [ lam, arg ]

        raw input =
            elm "stepRaw" [ p, input ]

        total input =
            elm "stepTotal" [ p, input ]

        armParams =
            [ ( "t", expression ), ( "f", expression ) ]

        lamParams =
            [ ( "x", string ), ( "body", expression ) ]

        isValue params expr =
            all (prog :: params) (FEq (elm "isValue" [ p, expr ]) (EBool True))

        short op b =
            let
                literal =
                    boolValue (EBool b)
            in
            all [ prog, ( "rhs", expression ) ] (FEq (total (value "Prim" [ e op [], items [ literal, EVar "rhs" ] ])) (just literal))

        pair a b =
            ECtor "Pair" [ a, b ]

        field k var =
            pair (EString k) (number var)

        matched pat result =
            FEq (elm "matchPattern" [ pat, v ]) (just result)

        different a b =
            FEq (elm "headsDistinct" [ a, b ]) (EBool True)

        xs =
            EVar "xs"

        ys =
            EVar "ys"

        zs =
            EVar "zs"

        append a b =
            call "List.append" [ a, b ]

        lists names =
            all (List.map (\name -> ( name, list (Generic "a") )) names)
    in
    [ ( "intIsValue", isValue [ ( "n", int ) ] (number n) )
    , ( "boolIsValue", isValue [ ( "b", bool ) ] (boolValue (EVar "b")) )
    , ( "lamIsValue", isValue lamParams lam )
    , ( "ifTrueSteps", all (prog :: armParams) (FEq (total (conditional True)) (just t)) )
    , ( "ifFalseSteps", all (prog :: armParams) (FEq (total (conditional False)) (just f)) )
    , ( "andShortCircuitFalse", short "PAnd" False )
    , ( "orShortCircuitTrue", short "POr" True )
    , ( "stepTotalIntStuck", all [ prog, ( "n", int ) ] (FEq (total (number n)) nothing) )
    , ( "stepRawMatchesIfTrue", all (prog :: armParams) (FEq (raw (conditional True)) (just t)) )
    , ( "strictBeta", all (prog :: (lamParams ++ armParams)) (FEq (raw (app (conditional True))) (just (app t))) )
    , ( "rawRecordStable", all [ prog, ( "x", int ), ( "y", int ) ] (FEq (raw (value "Record" [ items [ field "z" x, field "a" (EVar "y") ] ])) nothing) )
    , ( "matchWild", all [ ( "val", expression ) ] (matched (e "PWild" []) nil) )
    , ( "matchVar", all [ ( "x", string ), ( "val", expression ) ] (matched (e "PVar" [ x ]) (items [ pair x v ])) )
    , ( "headsDistinctTrueFalse", different (boolValue (EBool True)) (boolValue (EBool False)) )
    , ( "headsDistinctCtor", all [ ( "x", expression ) ] (different (value "Ctor" [ EString "Nothing", nil ]) (value "Ctor" [ EString "Just", items [ x ] ])) )
    , ( "substIntInvariant", all [ ( "x", string ), ( "rep", expression ), ( "n", int ) ] (FEq (elm "subst" [ x, EVar "rep", number n ]) (number n)) )
    , ( "listAppendEmpty", lists [ "xs" ] (FEq (append xs nil) xs) )
    , ( "listAppendAssoc", lists [ "xs", "ys", "zs" ] (FEq (append (append xs ys) zs) (append xs (append ys zs))) )
    ]
