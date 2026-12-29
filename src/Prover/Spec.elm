module Prover.Spec exposing
    ( Descent(..)
    , Environment
    , Formula(..)
    , IntAxiom(..)
    , Rule(..)
    , Theorem
    , admitMeasured
    , assumptionsOf
    , bindAll
    , bindAllIn
    , bindAllWarm
    , checkFormula
    , checkFormulaIn
    , closed
    , conclusionOf
    , contractSites
    , derives
    , formulaFreeVars
    , formulaKey
    , formulaToString
    , functionParams
    , inductionHypotheses
    , measureObligations
    , measureObligationsIn
    , operational
    , orderPreserved
    , prelude
    , prepare
    , program
    , programOf
    , prove
    , replaySteps
    , replayStepsLoop
    , step
    , substFormula
    , withinFormulaBudget
    )

{-| The LCF trusted inference kernel of `elm-prove`.

`Theorem` is opaque: ONLY `Spec.step` can construct a `Theorem`.
There are zero axioms for unproved claims, zero SMT oracles, and zero
external dependencies beyond the core semantics, types and elm/core.

This module is the permanent human-audited mathematical specification AND
the bootstrap validator that checks `CheckProof.elm`.

-}

import Array exposing (Array)
import Dict exposing (Dict)
import Prover.Elm as Elm exposing (Binder, Expr(..), PrimOp(..), Program, Sort(..))
import Prover.Numeric as Num
import Prover.Sites as Sites
import Prover.Typing as Typing
import Set exposing (Set)

{-| The kernel never takes a totality verdict from lowering or proof search.
Rebuild the core library and clear every caller-supplied admission. A changed
program must enter through this boundary again, even if it was read from an
existing environment. Only a checked measure can extend structural admission.
-}
type Environment
    = Environment Program Elm.ArithmeticCache

program : Environment -> Program
program (Environment prog _) =
    prog

prelude : Environment
prelude =
    Environment Elm.preludeProgram (Elm.buildArithmeticCache Elm.preludeProgram)

prepare : Program -> Result (List String) Environment
prepare raw =
    let
        core =
            Elm.preludeFor raw.target

        user =
            Dict.filter (\name _ -> not (Dict.member name core.funcs)) raw.funcs

        reset _ fn =
            { fn | isTotal = False }

        candidate =
            { raw
                | funcs = Dict.union core.funcs (Dict.map reset user)
                , types = Dict.union core.types raw.types
            }

        check ( key, fn ) =
            if key /= fn.name || not (String.contains "." key) || Dict.member key Typing.builtins then
                Just (key ++ ": invalid global declaration")

            else if not (Elm.validWitness fn.body) then
                Just (key ++ ": invalid declaration value or term budget")

            else
                Typing.declarationError Typing.Term candidate fn
    in
    if not (Typing.validConstructors candidate) then
        Err [ "Invalid constructor family or type scheme" ]

    else
        case List.filterMap check (Dict.toList user) ++ Dict.values (Elm.initializationErrors user) of
            [] ->
                if Dict.size user == Dict.size candidate.signatures then
                    Ok (structuralClosure Nothing candidate)

                else
                    Err [ "Signature without a declaration" ]

            errors ->
                Err errors

{-| In dependency order one pass suffices to reach the structural
fixed point, including following a new measured admission.
-}
structuralClosure : Maybe Elm.ArithmeticCache -> Program -> Environment
structuralClosure existing initial =
    let
        admit fn prog =
            if Elm.recursionDescends prog fn && Elm.dependenciesTotal prog fn then
                Elm.addFunc { fn | isTotal = True } prog

            else
                prog

        nextProg =
            Dict.filter (\_ fn -> not fn.isTotal) initial.funcs
                |> Elm.dependencyOrder
                |> List.foldl admit initial
    in
    case existing of
        Just cache ->
            Environment nextProg cache

        Nothing ->
            Environment nextProg (Elm.buildArithmeticCache nextProg)

type NumericDomain
    = Unrestricted
    | LocalInt (Set String)
    | AllInt

{-| Opaque proven judgment: `assumptions ⊢ conclusion` under `program`.
Constructor is intentionally NOT exposed.
-}
type Theorem
    = Theorem
        { program : Program
        , cache : Elm.ArithmeticCache
        , assumptions : Assumptions
        , context : Typing.Context
        , conclusion : Tree
        , domain : NumericDomain
        }

programOf : Theorem -> Program
programOf (Theorem t) =
    t.program

assumptionsOf : Theorem -> List Formula
assumptionsOf (Theorem t) =
    Dict.values t.assumptions

conclusionOf : Theorem -> Formula
conclusionOf (Theorem t) =
    materialize True t.conclusion

type Formula
    = FTrue
    | FFalse
    | FEq Expr Expr
    | FEval Expr Expr
    | FReach Expr Expr
    | FNot Formula
    | FAnd Formula Formula
    | FOr Formula Formula
    | FImplies Formula Formula
    | FForAll Binder Formula
    | FExists Binder Formula

{-| Algebraic and order laws. Applicability depends on the checked target.
-}
type IntAxiom
    = AxAddZeroRight Expr
    | AxAddZeroLeft Expr
    | AxAddComm Expr Expr
    | AxAddAssoc Expr Expr Expr
    | AxSubSelf Expr
    | AxSubAdd Expr Expr
    | AxAddSub Expr Expr
    | AxLeRefl Expr
    | AxLeTrans Expr Expr Expr
    | AxLeAntisym Expr Expr
    | AxLeAddMono Expr Expr Expr
    | AxLeAddCancel Expr Expr Expr
    | AxLtToLeSucc Expr Expr
    | AxLeSuccToLt Expr Expr
    | AxLtToLe Expr Expr
    | AxNotLeToGt Expr Expr
    | AxNotLtToLe Expr Expr
    | AxGtToLt Expr Expr
    | AxGeToLe Expr Expr
    | AxEqBoolTrue Expr Expr
    | AxEqBoolFalse Expr Expr
    | AxEqBoolRefl Expr
    | AxNotBool Expr

type Rule
    = RTrueIntro
    | RAssume Formula
    | RDischarge Formula
    | RModusPonens
    | RAndIntro
    | RAndLeft
    | RAndRight
    | ROrLeft Formula
    | ROrRight Formula
    | ROrElim
    | RNotIntro Formula
    | RNotElim
    | RExFalso Formula
    | RRefl Expr
    | RSym
    | RTrans
    | RStepTotal Expr
    | RStepRaw Expr
    | RDelta Expr
    | REvalRefl Expr
    | REvalTrans
    | RFinish
    | RSubst String Formula
    | RCtorDisj
    | RCtorInj Int
    | RForAllIntro Binder
    | RForAllElim Expr
    | RExistsIntro Expr Binder Formula
    | RInduct String Binder Formula (List ( String, List String ))
    | RNatInduct String Formula
    | RBoolCases Expr
    | RIntAxiom IntAxiom

type alias Assumptions =
    Dict String Formula

{-| Discharge logical assumptions and all local value dependencies, even
if a variable has disappeared from the conclusion during elimination.
-}
closed : Formula -> Theorem -> Bool
closed goal (Theorem t) =
    Dict.isEmpty t.assumptions && Dict.isEmpty t.context && withinFormulaBudget goal && sameTree t.conclusion (tree goal) && not (containsOperational False goal) && checkFormulaWith t.cache (t.domain /= Unrestricted) t.program [] goal == Ok Dict.empty

operational : Formula -> Bool
operational =
    containsOperational True

containsOperational : Bool -> Formula -> Bool
containsOperational includeEval formula =
    let go = containsOperational includeEval in
    case formula of
        FReach _ _ -> True
        FEval _ _ -> includeEval
        FAnd p q -> go p || go q
        FOr p q -> go p || go q
        FImplies p q -> go p || go q
        FNot p -> go p
        FForAll _ p -> go p
        FExists _ p -> go p
        FTrue -> False
        FFalse -> False
        FEq _ _ -> False

formulaKey : Formula -> String
formulaKey formula =
    let
        pair tag a b = tag ++ String.fromInt (String.length a) ++ ":" ++ a ++ b
        binary tag p q = pair tag (formulaKey p) (formulaKey q)
        terms tag a b = pair tag (Elm.structuralKey a) (Elm.structuralKey b)
        quant tag x body = pair tag (pair "v" x.name (Elm.sortKey x.sort)) (formulaKey body)
    in
    case formula of
        FTrue -> "t"
        FFalse -> "f"
        FEq a b -> terms "=" a b
        FEval a b -> terms "e" a b
        FReach a b -> terms "r" a b
        FAnd p q -> binary "&" p q
        FOr p q -> binary "|" p q
        FImplies p q -> binary ">" p q
        FNot p -> "!" ++ formulaKey p
        FForAll x p -> quant "A" x p
        FExists x p -> quant "E" x p

removeFormula : Formula -> Assumptions -> Assumptions
removeFormula target =
    Dict.remove (formulaKey target)

sameProgram : Program -> List Theorem -> Bool
sameProgram prog thms =
    List.all (\t -> programOf t == prog) thms

type alias Meta =
    { size : Int, depth : Int, h1 : Int, h2 : Int, narrowed : Bool }

{-| An introduction may refer to the same conclusion twice. Intern equal
children at that boundary and retain a single edge for repeated conjunctions.
Cached size, depth, and dual hashes make budget checks and unequal-tree
rejections O(1), while `Eq` retains any equality sort strictly narrower than
its standalone principal type.
-}
type Tree
    = Tree Meta TreeBody

type TreeBody
    = Leaf Formula
    | Eq (Maybe Sort) Expr Expr
    | Twice Tree
    | Both Tree Tree
    | Either Tree Tree
    | Given Formula Tree
    | All Binder Tree

metaOf : Tree -> Meta
metaOf (Tree m _) =
    m

bodyOf : Tree -> TreeBody
bodyOf (Tree _ b) =
    b

mix1 : Int -> Int -> Int
mix1 acc v =
    modBy 1048573 (acc * 31 + v + 1)

mix2 : Int -> Int -> Int
mix2 acc v =
    modBy 4194301 (acc * 131 + v + 7)

mixPair : Int -> ( Int, Int ) -> ( Int, Int ) -> ( Int, Int )
mixPair tag ( a1, a2 ) ( b1, b2 ) =
    ( mix1 (tag + a1) b1, mix2 (tag + a2) b2 )

hashStr : String -> ( Int, Int )
hashStr s =
    let len = modBy 1048573 (String.length s) in
    ( mix1 len 1, mix2 len 3 )

hashExpr : Expr -> ( Int, Int )
hashExpr expr =
    case expr of
        EVar x -> hashStr x
        EGlobal x -> let ( a, b ) = hashStr x in ( mix1 2 a, mix2 2 b )
        EInt n -> ( modBy 1048573 n, modBy 4194301 n )
        ECtor c _ -> let ( a, b ) = hashStr c in ( mix1 10 a, mix2 10 b )
        -- fallback-ok: Remaining expression shapes share a distinct structural tag.
        _ -> ( 15, 29 )

formulaMeta : Formula -> Meta
formulaMeta root =
    formulaMetaWalk 512 65536 0 17 31 [ root ]

formulaMetaWalk : Int -> Int -> Int -> Int -> Int -> List Formula -> Meta
formulaMetaWalk depth left maxD h1 h2 items =
    let over = { size = 65537, depth = 513, h1 = 0, h2 = 0, narrowed = False } in
    if depth <= 0 || left <= 0 then over
    else
        case items of
            [] -> { size = 65536 - left, depth = maxD, h1 = h1, h2 = h2, narrowed = False }
            f :: rest ->
                let
                    d = max maxD (513 - depth)
                    leaf tag t2 = { size = 65537 - left, depth = d, h1 = mix1 h1 tag, h2 = mix2 h2 t2, narrowed = False }
                    atom tag a b = if Elm.withinTermBudget a && Elm.withinTermBudget b then leaf tag tag else over
                    subMeta tag sub = formulaMetaWalk (depth - 1) (left - 1) d (mix1 h1 tag) (mix2 h2 tag) sub
                    after =
                        case f of
                            FTrue -> leaf 101 211
                            FFalse -> leaf 103 223
                            FEq a b -> atom 21 a b
                            FEval a b -> atom 22 a b
                            FReach a b -> atom 23 a b
                            FNot p -> subMeta 24 [ p ]
                            FAnd p q -> subMeta 25 [ p, q ]
                            FOr p q -> subMeta 26 [ p, q ]
                            FImplies p q -> subMeta 27 [ p, q ]
                            FForAll _ p -> subMeta 28 [ p ]
                            FExists _ p -> subMeta 29 [ p ]
                in
                if after.size > 65536 then after
                else
                    case rest of
                        [] -> after
                        _ :: _ -> formulaMetaWalk depth (65536 - after.size) after.depth after.h1 after.h2 rest

mkLeaf : Formula -> Tree
mkLeaf f =
    Tree (formulaMeta f) (Leaf f)

mkEq : Maybe Sort -> Expr -> Expr -> Tree
mkEq narrowed a b =
    let
        ok = Elm.withinTermBudget a && Elm.withinTermBudget b
        base = mixPair 21 (hashExpr a) (hashExpr b)
        ( h1, h2 ) =
            case narrowed of
                Nothing -> base
                Just s -> mixPair 37 base (hashStr (Elm.sortKey s))
    in
    Tree { size = if ok then 1 else 65537, depth = 1, h1 = h1, h2 = h2, narrowed = narrowed /= Nothing } (Eq narrowed a b)

cap65537 : Int -> Int
cap65537 n =
    case n of
        x ->
            if x > 65537 then 65537 else x

mkTwice : Tree -> Tree
mkTwice a =
    let m = metaOf a in
    Tree { size = cap65537 (1 + m.size), depth = cap65537 (1 + m.depth), h1 = mix1 31 m.h1, h2 = mix2 31 m.h2, narrowed = m.narrowed } (Twice a)

mkBoth : Tree -> Tree -> Tree
mkBoth a b =
    let
        ( ma, mb ) = ( metaOf a, metaOf b )
        ( h1, h2 ) = mixPair 32 ( ma.h1, ma.h2 ) ( mb.h1, mb.h2 )
    in
    Tree { size = cap65537 (1 + ma.size + mb.size), depth = cap65537 (1 + max ma.depth mb.depth), h1 = h1, h2 = h2, narrowed = ma.narrowed || mb.narrowed } (Both a b)

mkEither : Tree -> Tree -> Tree
mkEither a b =
    let
        ( ma, mb ) = ( metaOf a, metaOf b )
        ( h1, h2 ) = mixPair 33 ( ma.h1, ma.h2 ) ( mb.h1, mb.h2 )
    in
    Tree { size = cap65537 (1 + ma.size + mb.size), depth = cap65537 (1 + max ma.depth mb.depth), h1 = h1, h2 = h2, narrowed = ma.narrowed || mb.narrowed } (Either a b)

mkGiven : Formula -> Tree -> Tree
mkGiven p a =
    let
        ( mp, ma ) = ( formulaMeta p, metaOf a )
        ( h1, h2 ) = mixPair 34 ( mp.h1, mp.h2 ) ( ma.h1, ma.h2 )
    in
    Tree { size = cap65537 (1 + mp.size + ma.size), depth = cap65537 (1 + max mp.depth ma.depth), h1 = h1, h2 = h2, narrowed = ma.narrowed } (Given p a)

mkAll : Binder -> Tree -> Tree
mkAll x a =
    let
        ma = metaOf a
        ( h1, h2 ) = mixPair 35 (mixPair 36 (hashStr x.name) (hashStr (Elm.sortKey x.sort))) ( ma.h1, ma.h2 )
    in
    Tree { size = cap65537 (1 + ma.size), depth = cap65537 (1 + ma.depth), h1 = h1, h2 = h2, narrowed = ma.narrowed } (All x a)

sameMeta : Tree -> Tree -> Bool
sameMeta (Tree ma _) (Tree mb _) =
    ma.size == mb.size && ma.depth == mb.depth && ma.h1 == mb.h1 && ma.h2 == mb.h2 && ma.narrowed == mb.narrowed

sameTree : Tree -> Tree -> Bool
sameTree a b =
    sameMeta a b && a == b

stripSorts : Tree -> Tree
stripSorts ((Tree m body) as node) =
    if not m.narrowed then node
    else
        case body of
            Eq _ a b -> mkEq Nothing a b
            Twice p -> mkTwice (stripSorts p)
            Both p q -> both (stripSorts p) (stripSorts q)
            Either p q -> mkEither (stripSorts p) (stripSorts q)
            Given p q -> mkGiven p (stripSorts q)
            All x p -> mkAll x (stripSorts p)
            Leaf _ -> node

both : Tree -> Tree -> Tree
both a b =
    if sameTree a b then mkTwice a else mkBoth a b

tree : Formula -> Tree
tree f =
    case f of
        FEq a b -> mkEq Nothing a b
        FAnd p q -> both (tree p) (tree q)
        FOr p q -> mkEither (tree p) (tree q)
        FImplies p q -> mkGiven p (tree q)
        FForAll x p -> mkAll x (tree p)
        -- fallback-ok: Only shared logical constructors need specialized tree nodes.
        _ -> mkLeaf f

{-| Only the public observer needs both edges. Type checking, operational
restrictions and free-variable collection need each identical child once.
-}
materialize : Bool -> Tree -> Formula
materialize expand (Tree _ body) =
    let visit = materialize expand in
    case body of
        Leaf f -> f
        Eq _ a b -> FEq a b
        Twice p ->
            let child = visit p in
            if expand then FAnd child child else child
        Both p q -> FAnd (visit p) (visit q)
        Either p q -> FOr (visit p) (visit q)
        Given p q -> FImplies p (visit q)
        All x p -> FForAll x (visit p)

{-| Bound the size and nesting of the compact traversal in O(1) via cached
tree metadata.
-}
withinFormulaBudget : Formula -> Bool
withinFormulaBudget f =
    let m = formulaMeta f in
    m.size <= 65536 && m.depth <= 512

withinBudget : Tree -> Bool
withinBudget node =
    let m = metaOf node in
    m.size <= 65536 && m.depth <= 512

{-| Rename bound occurrences apart before solving the joint constraints.
The fresh names are disjoint from all free names of the input.
-}
checkFormula : Program -> List Typing.Context -> Formula -> Result String Typing.Context
checkFormula prog contexts formula =
    checkFormulaWith (Elm.buildArithmeticCache prog) False prog contexts formula

checkFormulaIn : Environment -> List Typing.Context -> Formula -> Result String Typing.Context
checkFormulaIn (Environment prog cache) =
    checkFormulaWith cache False prog

checkFormulaWith : Elm.ArithmeticCache -> Bool -> Program -> List Typing.Context -> Formula -> Result String Typing.Context
checkFormulaWith cache rejectPolyGlobals prog contexts formula =
    checkFormulaSorts cache rejectPolyGlobals prog contexts [] formula |> Result.map Tuple.first

checkFormulaSorts : Elm.ArithmeticCache -> Bool -> Program -> List Typing.Context -> List ( Expr, Sort ) -> Formula -> Result String ( Typing.Context, Dict String Sort )
checkFormulaSorts cache rejectPolyGlobals prog contexts extraTerms formula =
    checkFormulaSortsWarm cache rejectPolyGlobals prog contexts extraTerms formula |> Result.map (\( _, ctx, sorts ) -> ( ctx, sorts ))

checkFormulaSortsWarm : Elm.ArithmeticCache -> Bool -> Program -> List Typing.Context -> List ( Expr, Sort ) -> Formula -> Result String ( Elm.ArithmeticCache, Typing.Context, Dict String Sort )
checkFormulaSortsWarm cache rejectPolyGlobals prog contexts extraTerms formula =
    if not (withinFormulaBudget formula) then
        Err "Formula or expression exceeds the checked budget"
    else
        let
            avoid =
                Set.union (formulaFreeVars formula) (Set.fromList (List.concatMap Dict.keys contexts))

            go curCache path locals f =
                let
                    binary p q =
                        go curCache (path ++ "l") locals p
                            |> Result.andThen (\( c1, t1, q1 ) -> go c1 (path ++ "r") locals q |> Result.map (\( c2, t2, q2 ) -> ( c2, t1 ++ t2, q1 ++ q2 )))

                    terms recordEq a b =
                        let
                            sort = Generic ("=" ++ path)
                            lower = Elm.substMany (Dict.toList locals)
                            queries = if recordEq then [ ( path, sort ) ] else []
                            ( okA, c1 ) = Elm.safeArithmeticWithCache curCache prog a
                            ( okB, c2 ) = if okA then Elm.safeArithmeticWithCache c1 prog b else ( False, c1 )
                        in
                        if okB then
                            Ok ( c2, [ ( lower a, sort ), ( lower b, sort ) ], queries )
                        else if Num.exactRequired prog.target then
                            Err "Unsafe arithmetic in js. Could not establish safe integer bounds for every intermediate within the reduction budget."
                        else
                            Err "Unsafe arithmetic or expression exceeds the checked reduction budget"

                    quant x p =
                        let v = Elm.freshName avoid ("$:" ++ path) in
                        if validBinder prog x && not (Dict.member x.name locals) then
                            go curCache (path ++ "q") (Dict.insert x.name (EVar v) locals) p
                                |> Result.map (\( c1, ts, qs ) -> ( c1, ( EVar v, Typing.rigid x.sort ) :: ts, qs ))
                        else
                            Err ("Invalid binder " ++ x.name)
                in
                case f of
                    FTrue -> Ok ( curCache, [], [] )
                    FFalse -> Ok ( curCache, [], [] )
                    FEq a b -> terms True a b
                    FEval a b -> if Elm.isValue prog b then terms False a b else Err "Evaluation requires a value endpoint"
                    FReach a b -> terms False a b
                    FAnd p q -> binary p q
                    FOr p q -> binary p q
                    FImplies p q -> binary p q
                    FNot p -> go curCache path locals p
                    FForAll x p -> quant x p
                    FExists x p -> quant x p

            hasFreeNumeric sort =
                case sort of
                    Restricted req _ -> req == Elm.Numeric || req == Elm.Lawful Elm.Numeric
                    Named _ args -> List.any hasFreeNumeric args
                    Fields _ fs -> List.any (Tuple.second >> hasFreeNumeric) fs
                    -- fallback-ok: Rigid quantified variables and concrete sorts are not free polymorphic numbers.
                    _ -> False
        in
        go cache "" Dict.empty formula
            |> Result.andThen (\( nextCache, ts, qs ) -> Typing.judgeSorts rejectPolyGlobals prog contexts (extraTerms ++ ts) qs |> Result.map (\( ctx, sorts ) -> ( nextCache, ctx, sorts )))
            |> Result.andThen
                (\( nextCache, ctx, sorts ) ->
                    if rejectPolyGlobals && Dict.foldl (\_ s acc -> acc || hasFreeNumeric s) False sorts then
                        Err "Polymorphic numeric equality cannot rely on Int-only arithmetic"
                    else
                        Ok ( nextCache, Dict.filter (\x _ -> Set.member x avoid) ctx, sorts )
                )

canonicalSort : Set String -> Sort -> Sort
canonicalSort keep root =
    let
        go s ( seen, n ) =
            let
                rename x =
                    if Set.member x keep then ( x, ( seen, n ) )
                    else
                        case Dict.get x seen of
                            Just y -> ( y, ( seen, n ) )
                            Nothing ->
                                let y = "$" ++ String.fromInt n in
                                ( y, ( Dict.insert x y seen, n + 1 ) )
            in
            case s of
                Generic x -> Tuple.mapFirst Generic (rename x)
                Restricted req x -> Tuple.mapFirst (Restricted req) (rename x)
                Rigid _ _ -> ( s, ( seen, n ) )
                Named name args ->
                    let
                        stepArg a ( rev, st ) =
                            let ( a2, st2 ) = go a st in ( a2 :: rev, st2 )
                        ( revArgs, stFinal ) = List.foldl stepArg ( [], ( seen, n ) ) args
                    in
                    ( Named name (List.reverse revArgs), stFinal )
                Fields row fs ->
                    let
                        ( row2, st0 ) =
                            case row of
                                Nothing -> ( Nothing, ( seen, n ) )
                                Just r ->
                                    if String.startsWith "!" r then ( Just r, ( seen, n ) )
                                    else Tuple.mapFirst Just (rename r)
                        stepField ( k, t ) ( rev, st ) =
                            let ( t2, st2 ) = go t st in ( ( k, t2 ) :: rev, st2 )
                        ( revFs, stFinal ) = List.foldl stepField ( [], st0 ) fs
                    in
                    ( Fields row2 (List.reverse revFs), stFinal )
    in
    Tuple.first (go root ( Dict.empty, 0 ))

noNumericGlobals : Program -> Expr -> Bool
noNumericGlobals prog e =
    Set.toList (Elm.globals e)
        |> List.all
            (\g ->
                case Dict.get g prog.signatures of
                    Just s -> not (Typing.hasNumeric s)
                    Nothing ->
                        case Dict.get g Typing.builtins of
                            Just s -> not (Typing.hasNumeric s)
                            Nothing -> False
            )

exprSubsumedBy : Expr -> Expr -> Expr -> Bool
exprSubsumedBy a b c =
    if b == a || b == c then True
    else
        case ( a, b, c ) of
            ( ERecord fa, ERecord fb, ERecord fc ) -> subsumedFields fa fb fc
            ( ECtor ta xa, ECtor tb xb, ECtor tc xc ) -> ta == tb && tb == tc && subsumedList xa xb xc
            -- fallback-ok: Other middle expressions may impose extra type constraints and require full judgment.
            _ -> False

subsumedList : List Expr -> List Expr -> List Expr -> Bool
subsumedList xs ys zs =
    case ( xs, ys, zs ) of
        ( [], [], [] ) -> True
        ( a :: ra, b :: rb, c :: rc ) -> if exprSubsumedBy a b c then subsumedList ra rb rc else False
        -- fallback-ok: Mismatched arities are not structurally subsumed.
        _ -> False

subsumedFields : List ( String, Expr ) -> List ( String, Expr ) -> List ( String, Expr ) -> Bool
subsumedFields xs ys zs =
    case ( xs, ys, zs ) of
        ( [], [], [] ) -> True
        ( ( ka, a ) :: ra, ( kb, b ) :: rb, ( kc, c ) :: rc ) -> if ka == kb && kb == kc && exprSubsumedBy a b c then subsumedFields ra rb rc else False
        -- fallback-ok: Distinct or reordered record fields fall back to full judgment.
        _ -> False

monomorphicSort : Sort -> Bool
monomorphicSort s =
    case s of
        Named _ args -> List.all monomorphicSort args
        Rigid _ _ -> True
        Fields Nothing fs -> List.all (Tuple.second >> monomorphicSort) fs
        -- fallback-ok: Generic, restricted and open-row sorts are polymorphic.
        _ -> False

returnSortOf : Int -> Sort -> Maybe Sort
returnSortOf arity s =
    if arity <= 0 then Just s
    else
        case s of
            Named "->" [ _, rest ] -> returnSortOf (arity - 1) rest
            -- fallback-ok: Insufficient arrow stages yield no return sort.
            _ -> Nothing

monomorphicExpr : Program -> Typing.Context -> Expr -> Bool
monomorphicExpr prog context expr =
    case expr of
        EBool _ -> True
        EString _ -> True
        EChar _ -> True
        EUnit -> True
        EVar x -> Maybe.map monomorphicSort (Dict.get x context) == Just True
        EGlobal g -> Maybe.map monomorphicSort (Dict.get g prog.signatures) == Just True
        ECtor c args -> Maybe.map monomorphicSort (Dict.get c prog.constructors |> Maybe.andThen (returnSortOf (List.length args))) == Just True
        EPrim op _ -> List.member op [ PEq, PNeq, PLt, PLe, PGt, PGe, PAnd, POr, PNot, PIntDiv, PModBy, PStrLen ]
        EApp _ _ ->
            let ( head, args ) = Elm.unrollApp expr in
            case head of
                EGlobal g -> Maybe.map monomorphicSort (Dict.get g prog.signatures |> Maybe.andThen (returnSortOf (List.length args))) == Just True
                -- fallback-ok: Only global applications with a monomorphic return sort are guaranteed monomorphic.
                _ -> False
        EIf _ t f -> monomorphicExpr prog context t || monomorphicExpr prog context f
        ELet x _ _ body -> monomorphicExpr prog (Dict.remove x context) body
        ECase _ arms -> List.any (\( pat, body ) -> monomorphicExpr prog (Set.foldl Dict.remove context (Elm.patternVars pat)) body) arms
        -- fallback-ok: Other expressions may carry polymorphic or numeric type variables.
        _ -> False

compatibleMonoContexts : Typing.Context -> Typing.Context -> Bool
compatibleMonoContexts c1 c2 =
    let
        ok1 =
            Dict.foldl
                (\k s acc ->
                    acc
                        && monomorphicSort s
                        && (case Dict.get k c2 of
                                Just s2 -> s == s2
                                Nothing -> True
                           )
                )
                True
                c1
    in
    ok1 && Dict.foldl (\_ s acc -> acc && monomorphicSort s) True c2

narrowedEqSort : Program -> Typing.Context -> Sort -> Expr -> Expr -> Maybe Sort
narrowedEqSort prog context derived a b =
    if monomorphicExpr prog context a || monomorphicExpr prog context b then
        Nothing
    else
        let
            ctxVars = Dict.foldl (\_ t -> Set.union (Typing.variables t)) Set.empty context
            frozenCtx = Dict.map (\_ -> Typing.freeze ctxVars) context
            frozenDerived = Typing.freeze ctxVars derived
            contraVars s =
                case s of
                    Named "->" [ arg, res ] -> Set.union (Typing.variables arg) (contraVars res)
                    Named _ args -> List.foldl (\t acc -> Set.union (contraVars t) acc) Set.empty args
                    Fields _ fs -> List.foldl (\(_, t) acc -> Set.union (contraVars t) acc) Set.empty fs
                    -- fallback-ok: Atomic and variable sorts introduce no contravariant arrow domains.
                    _ -> Set.empty
            covariantInt principal =
                let
                    contra = contraVars principal
                    defaultPos = Typing.substitute (\req name -> if req == Elm.Numeric && not (Set.member name contra) then Typing.int else Restricted req name) Generic principal
                in
                noNumericGlobals prog a && noNumericGlobals prog b && Typing.generalEnough prog frozenDerived defaultPos
        in
        case Typing.judgeSorts False prog [ frozenCtx ] [ ( a, Generic "$eq" ), ( b, Generic "$eq" ) ] [ ( "$eq", Generic "$eq" ) ] of
            Ok ( _, resolved ) ->
                case Dict.get "$eq" resolved of
                    Just principal ->
                        if Typing.generalEnough prog frozenDerived principal || covariantInt principal then Nothing
                        else Just (canonicalSort ctxVars derived)
                    Nothing -> Just (canonicalSort ctxVars derived)
            Err _ -> Just (canonicalSort ctxVars derived)

collectNarrowed : Bool -> String -> Tree -> List ( String, Sort )
collectNarrowed expandTwice path (Tree m body) =
    if not m.narrowed then []
    else
        case body of
            Eq (Just s) _ _ -> [ ( path, s ) ]
            Twice p ->
                if expandTwice then collectNarrowed True (path ++ "l") p ++ collectNarrowed True (path ++ "r") p
                else collectNarrowed False path p
            Both p q -> collectNarrowed expandTwice (path ++ "l") p ++ collectNarrowed expandTwice (path ++ "r") q
            Either p q -> collectNarrowed expandTwice (path ++ "l") p ++ collectNarrowed expandTwice (path ++ "r") q
            Given _ q -> collectNarrowed expandTwice (path ++ "r") q
            All _ p -> collectNarrowed expandTwice (path ++ "q") p
            -- fallback-ok: Unnarrowed Eq and Leaf nodes carry no narrowed equality sorts.
            _ -> []

annotateTree : Program -> Typing.Context -> Dict String Sort -> String -> Tree -> Maybe Tree
annotateTree prog locals sorts path ((Tree _ body) as node) =
    case body of
        Eq m a b ->
            let
                chosen =
                    case Dict.get path sorts of
                        Just s -> narrowedEqSort prog locals s a b
                        Nothing -> m
            in
            Just (mkEq chosen a b)
        Twice p -> Maybe.map mkTwice (annotateTree prog locals sorts path p)
        Both p q -> Maybe.map2 both (annotateTree prog locals sorts (path ++ "l") p) (annotateTree prog locals sorts (path ++ "r") q)
        Either p q -> Maybe.map2 mkEither (annotateTree prog locals sorts (path ++ "l") p) (annotateTree prog locals sorts (path ++ "r") q)
        Given p q ->
            if noNarrowInFormula prog locals sorts (path ++ "l") p then
                Maybe.map (mkGiven p) (annotateTree prog locals sorts (path ++ "r") q)
            else Nothing
        All x p -> Maybe.map (mkAll x) (annotateTree prog (Dict.insert x.name (Typing.rigid x.sort) locals) sorts (path ++ "q") p)
        Leaf f -> if noNarrowInFormula prog locals sorts path f then Just node else Nothing

noNarrowInFormula : Program -> Typing.Context -> Dict String Sort -> String -> Formula -> Bool
noNarrowInFormula prog locals sorts path f =
    case f of
        FEq a b ->
            case Dict.get path sorts of
                Just s -> narrowedEqSort prog locals s a b == Nothing
                Nothing -> True
        FAnd p q -> noNarrowInFormula prog locals sorts (path ++ "l") p && noNarrowInFormula prog locals sorts (path ++ "r") q
        FOr p q -> noNarrowInFormula prog locals sorts (path ++ "l") p && noNarrowInFormula prog locals sorts (path ++ "r") q
        FImplies p q -> noNarrowInFormula prog locals sorts (path ++ "l") p && noNarrowInFormula prog locals sorts (path ++ "r") q
        FNot p -> noNarrowInFormula prog locals sorts path p
        FForAll x p -> noNarrowInFormula prog (Dict.insert x.name (Typing.rigid x.sort) locals) sorts (path ++ "q") p
        FExists x p -> noNarrowInFormula prog (Dict.insert x.name (Typing.rigid x.sort) locals) sorts (path ++ "q") p
        -- fallback-ok: Other atomic formulas contain no FEq nodes.
        _ -> True

annotateFormula : Program -> Typing.Context -> Dict String Sort -> String -> Formula -> Maybe Tree
annotateFormula prog locals sorts path f =
    case f of
        FEq a b ->
            let
                narrow =
                    Dict.get path sorts |> Maybe.andThen (\s -> narrowedEqSort prog locals s a b)
            in
            Just (mkEq narrow a b)
        FAnd p q -> Maybe.map2 both (annotateFormula prog locals sorts (path ++ "l") p) (annotateFormula prog locals sorts (path ++ "r") q)
        FOr p q -> Maybe.map2 mkEither (annotateFormula prog locals sorts (path ++ "l") p) (annotateFormula prog locals sorts (path ++ "r") q)
        FImplies p q ->
            if noNarrowInFormula prog locals sorts (path ++ "l") p then
                Maybe.map (mkGiven p) (annotateFormula prog locals sorts (path ++ "r") q)
            else Nothing
        FForAll x p -> Maybe.map (mkAll x) (annotateFormula prog (Dict.insert x.name (Typing.rigid x.sort) locals) sorts (path ++ "q") p)
        -- fallback-ok: Leaf formulas cannot carry narrowed FEq nodes inside them.
        _ -> if noNarrowInFormula prog locals sorts path f then Just (mkLeaf f) else Nothing

replaceAt : Int -> a -> List a -> List a
replaceAt idx val xs =
    let
        go i rev rest =
            case rest of
                [] -> List.reverse rev
                x :: tail ->
                    if i == 0 then List.reverse rev ++ (val :: tail)
                    else go (i - 1) (x :: rev) tail
    in
    go idx [] xs

eqSlot : String -> Maybe Sort -> Typing.Context -> ( Typing.Context, List ( Expr, Sort ) )
eqSlot name maybeSort ctx =
    case maybeSort of
        Nothing -> ( ctx, [] )
        Just s -> ( Dict.insert name s ctx, [ ( EVar name, Generic "$eq" ) ] )

validBinder : Program -> Binder -> Bool
validBinder prog binder =
    Elm.variable binder.name && not (Dict.member binder.name prog.funcs) && Typing.validate prog binder.sort

{-| A binding and the context used to prove it are derived together. Even
a malformed subterm under an unused variable must pass formula checking.
-}
bindAll : Program -> Typing.Context -> List String -> Formula -> Result String ( Typing.Context, Formula )
bindAll prog =
    bindAllWith (Elm.buildArithmeticCache prog) prog

bindAllIn : Environment -> Typing.Context -> List String -> Formula -> Result String ( Typing.Context, Formula )
bindAllIn env types names body =
    bindAllWarm env types names body |> Result.map (\( _, ctx, full ) -> ( ctx, full ))

bindAllWarm : Environment -> Typing.Context -> List String -> Formula -> Result String ( Environment, Typing.Context, Formula )
bindAllWarm (Environment prog cache) types names body =
    bindAllWithWarm cache prog types names body |> Result.map (\( nextCache, ctx, full ) -> ( Environment prog nextCache, ctx, full ))

bindAllWith : Elm.ArithmeticCache -> Program -> Typing.Context -> List String -> Formula -> Result String ( Typing.Context, Formula )
bindAllWith cache prog types names body =
    bindAllWithWarm cache prog types names body |> Result.map (\( _, ctx, full ) -> ( ctx, full ))

bindAllWithWarm : Elm.ArithmeticCache -> Program -> Typing.Context -> List String -> Formula -> Result String ( Elm.ArithmeticCache, Typing.Context, Formula )
bindAllWithWarm cache prog types names body =
    let
        close ( nextCache, inferred, _ ) =
            let
                context = Dict.union types inferred |> Dict.map (\_ -> Typing.releaseVariables)
                -- fallback-ok: An unused binder is universally polymorphic.
                wrap name = FForAll (Binder name (Maybe.withDefault (Generic ("_" ++ name)) (Dict.get name context)))
            in
            ( nextCache, context, List.foldr wrap body names )
    in
    checkFormulaSortsWarm cache False prog [ types ] [] body |> Result.map close

{-| In a pointwise equality of strict applications a common argument
can be specialized even when its termination is unknown. Evaluation in
both expressions first forces exactly that argument. If it returns, the
universal theorem applies to its value. This congruence does not apply
to witnesses, operational claims, or arbitrary logical formulas.
-}
strictEquality : Program -> String -> Formula -> Bool
strictEquality prog x body =
    let
        strict expr =
            case expr of
                EApp fn arg ->
                    if arg == EVar x then
                        Elm.isValue prog fn && not (Set.member x (Elm.freeVars fn))

                    else
                        strict fn && not (Set.member x (Elm.freeVars arg))

                -- fallback-ok: A strict common argument must be syntactically identical.
                _ ->
                    False
    in
    case body of
        FEq a b ->
            strict a && strict b

        -- fallback-ok: Other formulas do not prove evaluation of the witness.
        _ ->
            False

permittedInstance : Bool -> Program -> Binder -> Expr -> Formula -> Bool
permittedInstance universal prog binder expr body =
    validBinder prog binder
        && Elm.validWitness expr
        && (Elm.isValue prog expr
                || (not (operational body)
                        && (Elm.isTotalExpr prog expr || (universal && strictEquality prog binder.name body))
                   )
           )

{-| Check the actual hole before replacing it with a value that no
longer mentions its domain. A fresh local cannot bind a caller's name.
-}
checkSlot : List Typing.Context -> Set String -> Sort -> (List Typing.Context -> Expr -> Result String Typing.Context) -> Result String Typing.Context
checkSlot contexts names sort check =
    let
        slot =
            Elm.freshName (Set.union names (Set.fromList (List.concatMap Dict.keys contexts))) "$slot"
    in
    check (Dict.singleton slot sort :: contexts) (EVar slot)
        |> Result.map (Dict.remove slot)

ruleContextWith : Elm.ArithmeticCache -> Program -> Rule -> List Theorem -> Maybe Typing.Context
ruleContextWith cache prog rule premises =
    let
        contexts =
            List.map (\(Theorem th) -> th.context) premises

        terms ts =
            Typing.judge prog contexts ts |> Result.toMaybe

        check =
            checkFormulaWith cache False prog

        formula f =
            check contexts f |> Result.toMaybe

        term e =
            terms [ ( e, Generic "term" ) ]

        generalize binder context =
            if validBinder prog binder then
                Typing.judge prog [ context ] [ ( EVar binder.name, Typing.rigid binder.sort ) ]
                    |> Result.map (Dict.remove binder.name)
                    |> Result.toMaybe

            else
                Nothing
    in
    case ( rule, premises ) of
        ( RAssume p, _ ) ->
            formula p

        ( RDischarge p, _ ) ->
            formula p

        ( ROrLeft p, _ ) ->
            formula p

        ( ROrRight p, _ ) ->
            formula p

        ( RExFalso p, _ ) ->
            formula p

        ( RRefl e, _ ) ->
            term e

        ( RStepTotal e, _ ) ->
            term e

        ( RDelta e, _ ) ->
            term e

        ( RStepRaw e, _ ) ->
            term e

        ( REvalRefl e, _ ) ->
            term e

        ( RTrans, [ Theorem t1, Theorem t2 ] ) ->
            case ( bodyOf t1.conclusion, bodyOf t2.conclusion ) of
                ( Eq _ _ _, Eq _ _ _ ) -> Just Dict.empty
                -- fallback-ok: Transitivity requires two equality premises.
                _ -> Nothing

        ( REvalTrans, [ Theorem t1, Theorem t2 ] ) ->
            case ( bodyOf t1.conclusion, bodyOf t2.conclusion ) of
                ( Leaf (FReach a _), Leaf (FReach _ c) ) -> terms [ ( a, Generic "trans" ), ( c, Generic "trans" ) ]
                -- fallback-ok: Evaluation transitivity requires two reachability premises.
                _ -> Nothing

        ( RSubst x tmpl, [ Theorem eq, _ ] ) ->
            case bodyOf eq.conclusion of
                Eq _ _ _ ->
                    if Elm.variable x && withinFormulaBudget tmpl && not (operational tmpl) then Just Dict.empty else Nothing
                -- fallback-ok: Substitution requires an equality premise.
                _ -> Nothing

        ( RCtorInj _, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Eq _ (ECtor _ _) (ECtor _ _) -> Just Dict.empty
                -- fallback-ok: Injection requires an equality of constructors.
                _ -> Nothing

        ( RForAllIntro binder, [ Theorem th ] ) ->
            generalize binder th.context

        ( RExistsIntro e binder body, [ _ ] ) ->
            if permittedInstance False prog binder e body then
                check contexts (FExists binder body)
                    |> Result.andThen (\ctx -> Typing.judge prog [ ctx ] [ ( e, Typing.rigid binder.sort ) ])
                    |> Result.andThen (\ctx -> check [ ctx ] (substFormula binder.name e body))
                    |> Result.toMaybe

            else
                Nothing

        ( RInduct tn binder body vars, _ ) ->
            if tn /= Typing.typeName binder.sort || not (validBinder prog binder && Typing.inhabited prog binder.sort) then
                Nothing

            else
                let
                    branch ( name, fields ) (Theorem br) =
                        let
                            ctor =
                                ECtor name (List.map EVar fields)
                        in
                        Typing.judge prog [ br.context ] [ ( ctor, Typing.rigid binder.sort ) ]
                            |> Result.map (\ctx -> List.foldl Dict.remove ctx fields)
                in
                List.map2 branch vars premises
                    |> List.foldr (Result.map2 (::)) (Ok [])
                    |> Result.andThen (\ctxs -> check ctxs (FForAll binder body))
                    |> Result.toMaybe

        ( RNatInduct x body, _ ) ->
            if withinFormulaBudget body then
                terms [ ( EVar x, Typing.int ) ] |> Maybe.andThen (generalize (Binder x Typing.int))

            else
                Nothing

        ( RBoolCases b, _ ) ->
            terms [ ( b, Typing.bool ) ]

        ( RIntAxiom ax, _ ) ->
            checkedAxiom cache prog ax

        -- fallback-ok: Rules without new syntax inherit premise types. Inference checks arity.
        _ ->
            terms []

isSyntacticRefl : Theorem -> Bool
isSyntacticRefl (Theorem p) =
    p.domain == Unrestricted
        && Dict.isEmpty p.assumptions
        && (case bodyOf p.conclusion of
                Eq Nothing a b -> a == b
                -- fallback-ok: Only syntactic reflexivity preserves an unrelated numeric domain.
                _ -> False
           )

formulaHasNumericQuantifier : Formula -> Bool
formulaHasNumericQuantifier formula =
    case formula of
        FForAll binder p -> Typing.hasNumeric binder.sort || formulaHasNumericQuantifier p
        FExists binder p -> Typing.hasNumeric binder.sort || formulaHasNumericQuantifier p
        FAnd p q -> formulaHasNumericQuantifier p || formulaHasNumericQuantifier q
        FOr p q -> formulaHasNumericQuantifier p || formulaHasNumericQuantifier q
        FImplies p q -> formulaHasNumericQuantifier p || formulaHasNumericQuantifier q
        FNot p -> formulaHasNumericQuantifier p
        -- fallback-ok: Atomic formulas introduce no numeric quantifiers.
        _ -> False

hasNumericQuantifier : Tree -> Bool
hasNumericQuantifier (Tree _ body) =
    case body of
        All binder p -> Typing.hasNumeric binder.sort || hasNumericQuantifier p
        Both p q -> hasNumericQuantifier p || hasNumericQuantifier q
        Twice p -> hasNumericQuantifier p
        Either p q -> hasNumericQuantifier p || hasNumericQuantifier q
        Given p q -> formulaHasNumericQuantifier p || hasNumericQuantifier q
        Leaf f -> formulaHasNumericQuantifier f
        Eq _ _ _ -> False

formulaTypeVars : Formula -> Set String
formulaTypeVars formula =
    case formula of
        FForAll binder p ->
            Set.union (Typing.variables binder.sort) (formulaTypeVars p)

        FExists binder p ->
            Set.union (Typing.variables binder.sort) (formulaTypeVars p)

        FAnd p q ->
            Set.union (formulaTypeVars p) (formulaTypeVars q)

        FOr p q ->
            Set.union (formulaTypeVars p) (formulaTypeVars q)

        FImplies p q ->
            Set.union (formulaTypeVars p) (formulaTypeVars q)

        FNot p ->
            formulaTypeVars p

        -- fallback-ok: Atomic formulas introduce no quantified type variables.
        _ ->
            Set.empty

inheritDomain : Rule -> List Theorem -> NumericDomain -> Maybe NumericDomain
inheritDomain rule premises current =
    if current /= Unrestricted then
        Just current

    else if List.all (\(Theorem p) -> p.domain == Unrestricted) premises then
        Just Unrestricted

    else
        case ( rule, premises ) of
            ( RSym, [ Theorem p ] ) ->
                Just p.domain

            ( RForAllIntro binder, [ Theorem p ] ) ->
                case p.domain of
                    LocalInt allowed ->
                        if Typing.hasNumeric binder.sort && not (Set.member binder.name allowed) then
                            Nothing

                        else
                            Just (LocalInt (Set.remove binder.name allowed))

                    AllInt ->
                        if Typing.hasNumeric binder.sort then
                            Nothing

                        else
                            Just AllInt

                    Unrestricted ->
                        Just Unrestricted

            ( RTrans, [ p1, p2 ] ) ->
                if isSyntacticRefl p1 then
                    case p2 of
                        Theorem t2 ->
                            Just t2.domain

                else if isSyntacticRefl p2 then
                    case p1 of
                        Theorem t1 ->
                            Just t1.domain

                else
                    Just AllInt

            -- fallback-ok: Any other combination of wrapped premises restricts all numeric variables to Int.
            _ ->
                Just AllInt

restrictDomain : NumericDomain -> Theorem -> Maybe Theorem
restrictDomain domain (Theorem t) =
    case domain of
        AllInt ->
            if hasNumericQuantifier t.conclusion || List.any formulaHasNumericQuantifier (Dict.values t.assumptions) then
                Nothing

            else
                Just (Theorem { t | context = Dict.map (\_ -> Typing.specializeNumeric) t.context, domain = AllInt })

        -- fallback-ok: Unrestricted and locally scoped domains keep their inferred contexts.
        _ ->
            Just (Theorem { t | domain = domain })

step : Environment -> Rule -> List Theorem -> Maybe Theorem
step (Environment prog cache) rule premises =
    let
        ruleContext =
            ruleContextWith cache
    in
    if sameProgram prog premises then
        case ruleContext prog rule premises |> Maybe.andThen (\context -> inferRule cache prog context rule premises) of
            Just ((Theorem t) as derived) ->
                if withinBudget t.conclusion then
                    inheritDomain rule premises t.domain
                        |> Maybe.andThen (\domain -> restrictDomain domain derived)

                else
                    Nothing

            Nothing ->
                Nothing

    else
        Nothing

make : Elm.ArithmeticCache -> Program -> Typing.Context -> Assumptions -> Tree -> Theorem
make cache prog context assumptions conclusion =
    Theorem { program = prog, cache = cache, assumptions = assumptions, context = context, conclusion = conclusion, domain = Unrestricted }

reduced : Elm.ArithmeticCache -> Program -> Typing.Context -> (Expr -> Formula) -> Elm.Reduction -> Maybe Theorem
reduced cache prog context conclusion { value, integerContext } =
    let
        fact =
            tree (conclusion value)
    in
    case integerContext of
        Nothing ->
            Just (make cache prog context Dict.empty fact)

        Just wrap ->
            checkSlot [ context ] Set.empty Typing.int (\ctxs hole -> Typing.judge prog ctxs [ ( wrap hole, Generic "term" ) ])
                |> Result.toMaybe
                |> Maybe.map
                    (\ctx ->
                        let
                            allowed =
                                Dict.foldl (\k sort acc -> if Typing.hasNumeric sort then Set.insert k acc else acc) Set.empty ctx
                        in
                        Theorem { program = prog, cache = cache, context = ctx, assumptions = Dict.empty, conclusion = fact, domain = LocalInt allowed }
                    )

inferRule : Elm.ArithmeticCache -> Program -> Typing.Context -> Rule -> List Theorem -> Maybe Theorem
inferRule cache prog context rule premises =
    let
        build =
            make cache prog context

        mkThm hyps f =
            build hyps (tree f)
    in
    case ( rule, premises ) of
        ( RTrueIntro, [] ) ->
            Just (mkThm Dict.empty FTrue)

        ( RAssume p, [] ) ->
            Just (mkThm (Dict.singleton (formulaKey p) p) p)

        ( RDischarge p, [ Theorem t ] ) ->
            Just (build (removeFormula p t.assumptions) (mkGiven p t.conclusion))

        ( RModusPonens, [ Theorem imp, Theorem arg ] ) ->
            case bodyOf imp.conclusion of
                Given p q ->
                    if sameTree (tree p) arg.conclusion then
                        Just (build (Dict.union imp.assumptions arg.assumptions) q)
                    else Nothing
                -- fallback-ok: Modus ponens requires an implication.
                _ -> Nothing

        ( RAndIntro, [ Theorem a, Theorem b ] ) ->
            Just (build (Dict.union a.assumptions b.assumptions) (both a.conclusion b.conclusion))

        ( RAndLeft, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Both p _ -> Just (build t.assumptions p)
                Twice p -> Just (build t.assumptions p)
                -- fallback-ok: Only a conjunction has a left projection.
                _ -> Nothing

        ( RAndRight, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Both _ q -> Just (build t.assumptions q)
                Twice q -> Just (build t.assumptions q)
                -- fallback-ok: Only a conjunction has a right projection.
                _ -> Nothing

        ( ROrLeft q, [ Theorem a ] ) ->
            Just (build a.assumptions (mkEither a.conclusion (tree q)))

        ( ROrRight p, [ Theorem b ] ) ->
            Just (build b.assumptions (mkEither (tree p) b.conclusion))

        ( ROrElim, [ Theorem disj, Theorem leftImp, Theorem rightImp ] ) ->
            case ( bodyOf disj.conclusion, bodyOf leftImp.conclusion, bodyOf rightImp.conclusion ) of
                ( Either p q, Given p1 r1, Given q1 r2 ) ->
                    if sameTree p (tree p1) && sameTree q (tree q1) && sameTree r1 r2 then
                        Just (build (Dict.union disj.assumptions (Dict.union leftImp.assumptions rightImp.assumptions)) r1)
                    else Nothing
                -- fallback-ok: Elimination needs a disjunction and two implication branches.
                _ -> Nothing

        ( RNotIntro p, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Given p1 (Tree _ (Leaf FFalse)) ->
                    if p == p1 then Just (mkThm t.assumptions (FNot p)) else Nothing
                -- fallback-ok: Negation introduction requires a contradiction.
                _ -> Nothing

        ( RNotElim, [ Theorem np, Theorem p ] ) ->
            case bodyOf np.conclusion of
                Leaf (FNot p1) ->
                    if sameTree (tree p1) p.conclusion then
                        Just (mkThm (Dict.union np.assumptions p.assumptions) FFalse)
                    else Nothing
                -- fallback-ok: Negation elimination needs matching opposite premises.
                _ -> Nothing

        ( RExFalso q, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Leaf FFalse -> Just (mkThm t.assumptions q)
                -- fallback-ok: Ex falso requires a falsehood premise.
                _ -> Nothing

        ( RRefl e, [] ) ->
            Just (mkThm Dict.empty (FEq e e))

        ( RSym, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Eq m a b -> Just (build t.assumptions (mkEq m b a))
                -- fallback-ok: Only an equality can be reversed.
                _ -> Nothing

        ( RTrans, [ Theorem t1, Theorem t2 ] ) ->
            case ( bodyOf t1.conclusion, bodyOf t2.conclusion ) of
                ( Eq m1 a b, Eq m2 b2 c ) ->
                    if Elm.equivalent b b2 then
                        let mergedCtx = Dict.union t1.context t2.context in
                        if m1 == Nothing && m2 == Nothing && compatibleMonoContexts t1.context t2.context && (exprSubsumedBy a b c || (monomorphicExpr prog mergedCtx b && (monomorphicExpr prog mergedCtx a || monomorphicExpr prog mergedCtx c))) then
                            Just (make cache prog mergedCtx (Dict.union t1.assumptions t2.assumptions) (mkEq Nothing a c))
                        else
                            let
                                ( ctx1, ts1 ) = eqSlot "$s1" m1 t1.context
                                ( ctx2, ts2 ) = eqSlot "$s2" m2 t2.context
                                allTerms = [ ( a, Generic "$eq" ), ( b, Generic "$eq" ), ( c, Generic "$eq" ) ] ++ ts1 ++ ts2
                            in
                            Typing.judgeSorts False prog [ ctx1, ctx2 ] allTerms [ ( "$eq", Generic "$eq" ) ]
                                |> Result.toMaybe
                                |> Maybe.andThen
                                    (\( rawCtx, resolved ) ->
                                        let ctx = Dict.remove "$s1" (Dict.remove "$s2" rawCtx) in
                                        Dict.get "$eq" resolved
                                            |> Maybe.map (\derived -> make cache prog ctx (Dict.union t1.assumptions t2.assumptions) (mkEq (narrowedEqSort prog ctx derived a c) a c))
                                    )
                    else Nothing
                -- fallback-ok: Transitivity requires two composable equalities.
                _ -> Nothing

        ( RStepTotal e, [] ) ->
            Elm.totalReduction prog e |> Maybe.andThen (reduced cache prog context (\e2 -> FEq e e2))

        -- A finite, deterministic CBV transition preserves contextual
        -- equality even when no termination proof exists. Unlike stepTotal
        -- this cannot skip evaluation of a single non-value argument.
        ( RDelta e, [] ) ->
            Elm.rawReduction prog e |> Maybe.andThen (reduced cache prog context (\next -> FEq e next))

        ( RStepRaw e, [] ) ->
            Elm.rawReduction prog e |> Maybe.andThen (reduced cache prog context (\e2 -> FReach e e2))

        ( REvalRefl e, [] ) ->
            Just (mkThm Dict.empty (FReach e e))

        ( REvalTrans, [ Theorem t1, Theorem t2 ] ) ->
            case ( bodyOf t1.conclusion, bodyOf t2.conclusion ) of
                ( Leaf (FReach a b), Leaf (FReach b2 c) ) ->
                    if b == b2 then Just (mkThm (Dict.union t1.assumptions t2.assumptions) (FReach a c)) else Nothing
                -- fallback-ok: Evaluation chains require matching operational endpoints.
                _ -> Nothing

        ( RFinish, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Leaf (FReach a b) ->
                    if Elm.isValue prog b then Just (mkThm t.assumptions (FEval a b)) else Nothing
                -- fallback-ok: Only a reachability proof can be finished.
                _ -> Nothing

        ( RSubst var tmpl, [ Theorem eqThm, Theorem bodyThm ] ) ->
            case bodyOf eqThm.conclusion of
                Eq mEq a b ->
                    if sameTree (stripSorts bodyThm.conclusion) (tree (substFormula var a tmpl)) then
                        let
                            used =
                                Set.union (formulaFreeVars tmpl)
                                    (Set.union (Elm.freeVars a) (Set.union (Elm.freeVars b) (Set.fromList (Dict.keys eqThm.context ++ Dict.keys bodyThm.context))))
                            slot = Elm.freshName used "$eq"
                            ( eqCtx, eqExtra ) = eqSlot slot mEq eqThm.context
                            bodySorts = collectNarrowed True "" bodyThm.conclusion
                            addBodySort ( p, s ) ( cAcc, tAcc ) =
                                let k = "$b:" ++ p in
                                ( Dict.insert k s cAcc, ( EVar k, Generic ("=" ++ p) ) :: tAcc )
                            ( bodyCtx, bodyExtra ) = List.foldl addBodySort ( bodyThm.context, [] ) bodySorts
                            extra = ( a, Generic "$eq" ) :: ( b, Generic "$eq" ) :: ( EVar slot, Generic "$eq" ) :: eqExtra ++ bodyExtra
                            resultFormula = substFormula var b tmpl
                            dropSlots c = List.foldl (\( p, _ ) -> Dict.remove ("$b:" ++ p)) (Dict.remove slot c) bodySorts
                        in
                        checkFormulaSortsWarm cache False prog [ eqCtx, bodyCtx ] extra (substFormula var (EVar slot) tmpl)
                            |> Result.andThen
                                (\( nextCache, rawCtx, beforeSorts ) ->
                                    let ctx = dropSlots rawCtx in
                                    checkFormulaWith nextCache False prog [ ctx ] resultFormula
                                        |> Result.andThen
                                            (\finalCtx ->
                                                case annotateFormula prog finalCtx beforeSorts "" resultFormula of
                                                    Just annotated -> Ok (make nextCache prog finalCtx (Dict.union eqThm.assumptions bodyThm.assumptions) annotated)
                                                    Nothing -> Err "Narrowed equality inside non-shared formula"
                                            )
                                )
                            |> Result.toMaybe
                    else Nothing
                -- fallback-ok: A substitution needs an equality.
                _ -> Nothing

        ( RCtorDisj, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Eq _ a b ->
                    if Elm.headsDistinct a b && defined prog a && defined prog b then Just (mkThm t.assumptions FFalse) else Nothing
                -- fallback-ok: Disjointness needs a constructor equality.
                _ -> Nothing

        ( RCtorInj idx, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                Eq m (ECtor c1 args1) (ECtor c2 args2) ->
                    if c1 == c2 && List.length args1 == List.length args2 && List.all (defined prog) args1 && List.all (defined prog) args2 then
                        Maybe.map2
                            (\x y ->
                                let
                                    slot = Elm.freshName (Set.fromList (Dict.keys t.context)) "$field"
                                    ( ctorCtx, ctorExtra ) = eqSlot "$ctor" m t.context
                                    probe = ECtor c1 (replaceAt idx (EVar slot) args1)
                                    allTerms = [ ( ECtor c1 args1, Generic "$eq" ), ( ECtor c2 args2, Generic "$eq" ), ( probe, Generic "$eq" ), ( EVar slot, Generic "$f" ) ] ++ ctorExtra
                                in
                                Typing.judgeSorts False prog [ ctorCtx ] allTerms [ ( "$f", Generic "$f" ) ]
                                    |> Result.toMaybe
                                    |> Maybe.andThen
                                        (\( rawCtx, resolved ) ->
                                            let ctx = Dict.remove "$ctor" (Dict.remove slot rawCtx) in
                                            Dict.get "$f" resolved
                                                |> Maybe.map (\fieldSort -> make cache prog ctx t.assumptions (mkEq (narrowedEqSort prog ctx fieldSort x y) x y))
                                        )
                            )
                            (getAt idx args1)
                            (getAt idx args2)
                            |> Maybe.andThen identity
                    else Nothing
                -- fallback-ok: Injection needs an equality of constructors.
                _ -> Nothing

        ( RForAllIntro x, [ Theorem t ] ) ->
            if List.any (\h -> Set.member x.name (formulaFreeVars h)) (Dict.values t.assumptions) then Nothing
            else Just (build t.assumptions (mkAll x t.conclusion))

        ( RForAllElim e, [ Theorem t ] ) ->
            case bodyOf t.conclusion of
                All x body ->
                    let bodyFormula = materialize False body in
                    if permittedInstance True prog x e bodyFormula then
                        Typing.specialize (Dict.isEmpty t.assumptions) (formulaTypeVars bodyFormula) prog context x.sort e
                            |> Result.andThen
                                (\( ctx, specialize ) ->
                                    let
                                        appliedRaw = substTree specialize (Dict.singleton x.name e) body
                                        appliedFormula = materialize False appliedRaw
                                        frozen = Dict.map (\_ -> Typing.freeze (formulaTypeVars appliedFormula)) ctx
                                    in
                                    if not (metaOf body).narrowed && monomorphicExpr prog frozen e then
                                        checkFormulaWith cache False prog [ frozen ] appliedFormula
                                            |> Result.map (\checked -> make cache prog checked t.assumptions appliedRaw)
                                    else
                                        let
                                            elimVar = Elm.freshName (Set.union (formulaFreeVars bodyFormula) (Set.fromList (Dict.keys ctx))) "$elim"
                                            bodySorts = collectNarrowed False "" body
                                            addBodySort ( p, s ) ( cAcc, tAcc ) =
                                                let k = "$b:" ++ p in
                                                ( Dict.insert k (Typing.freeze (formulaTypeVars appliedFormula) (specialize s)) cAcc, ( EVar k, Generic ("=" ++ p) ) :: tAcc )
                                            elimSort = Typing.freeze (formulaTypeVars appliedFormula) (specialize x.sort)
                                            ( bodyCtx, bodyExtra ) = List.foldl addBodySort ( Dict.insert elimVar elimSort frozen, [] ) bodySorts
                                            beforeFormula = materialize False (substTree specialize (Dict.singleton x.name (EVar elimVar)) body)
                                            beforeResult =
                                                checkFormulaSortsWarm cache False prog [ bodyCtx ] bodyExtra beforeFormula
                                                    |> Result.map (\( nextCache, _, sorts ) -> ( nextCache, sorts ))
                                        in
                                        beforeResult
                                            |> Result.andThen
                                                (\( nextCache, beforeSorts ) ->
                                                    checkFormulaWith nextCache False prog [ frozen ] appliedFormula
                                                        |> Result.andThen
                                                            (\checked ->
                                                                case annotateTree prog checked beforeSorts "" appliedRaw of
                                                                    Just annotated -> Ok (make nextCache prog checked t.assumptions annotated)
                                                                    Nothing -> Err "Narrowed equality inside non-shared formula"
                                                            )
                                                )
                                )
                            |> Result.toMaybe
                    else Nothing
                -- fallback-ok: Only a universal premise can be specialized.
                _ -> Nothing

        ( RExistsIntro e x body, [ Theorem t ] ) ->
            if sameTree t.conclusion (tree (substFormula x.name e body)) then Just (mkThm t.assumptions (FExists x body)) else Nothing

        ( RInduct typeName varName body ctorVars, branchThms ) ->
            checkStructuralInduction cache prog context typeName varName body ctorVars branchThms

        ( RNatInduct varName body, [ Theorem baseThm, Theorem stepThm ] ) ->
            let
                baseExpected = substFormula varName (EInt 0) body
                stepExpected = substFormula varName (EPrim PAdd [ EVar varName, EInt 1 ]) body
                nonNegHyp = FEq (EPrim PLe [ EInt 0, EVar varName ]) (EBool True)
                stepHyps = stepThm.assumptions |> removeFormula body |> removeFormula nonNegHyp
                varLeaks =
                    List.any (\h -> Set.member varName (formulaFreeVars h)) (Dict.values stepHyps)
                        || List.any (\h -> Set.member varName (formulaFreeVars h)) (Dict.values baseThm.assumptions)
            in
            if sameTree baseThm.conclusion (tree baseExpected) && sameTree stepThm.conclusion (tree stepExpected) && not varLeaks then
                Just (mkThm (Dict.union baseThm.assumptions stepHyps) (FForAll (Binder varName Typing.int) (FImplies nonNegHyp body)))
            else Nothing

        ( RBoolCases bExpr, [ Theorem tTrue, Theorem tFalse ] ) ->
            if Elm.isTotalExpr prog bExpr && sameTree tTrue.conclusion tFalse.conclusion then
                let
                    hypsT = removeFormula (FEq bExpr (EBool True)) tTrue.assumptions
                    hypsF = removeFormula (FEq bExpr (EBool False)) tFalse.assumptions
                in
                Just (build (Dict.union hypsT hypsF) tTrue.conclusion)
            else Nothing

        ( RIntAxiom ax, [] ) ->
            Just (mkThm Dict.empty (intAxiomFormula ax))

        -- fallback-ok: Reject every unmatched rule and premise shape.
        _ ->
            Nothing

defined : Program -> Expr -> Bool
defined prog expr =
    Elm.isValue prog expr || Elm.isTotalExpr prog expr

type Descent
    = Direct String
    | Guarded

{-| Induct on finite constructor size. Only a field of the exact recursive
type gets an unconditional hypothesis. In a list or Maybe, the child is
strictly smaller only after a decomposition has been proved. Use raw CBV
evaluation to the field value as the guard, so membership never depends
on a partial equality test. Empty containers supply no such evidence.

Compare the original schemes, including all parameters and qualifications,
before instantiating them at the induction binder.

-}
inductionHypotheses : Program -> Binder -> Formula -> String -> List String -> List ( Descent, Formula )
inductionHypotheses prog binder body ctor vars =
    let
        avoid =
            Set.union (Set.fromList vars) (formulaFreeVars body)

        child =
            Elm.freshName avoid "$child"

        before =
            Elm.freshName avoid "$prefix"

        after =
            Elm.freshName avoid "$suffix"

        list =
            Named "List" [ binder.sort ]

        predicate variable =
            substFormula binder.name (EVar variable) body

        guarded field extra decomposition =
            ( Guarded
            , List.foldr FForAll
                (FImplies (FEval decomposition (EVar field)) (predicate child))
                (Binder child binder.sort :: extra)
            )

        hypothesis parent field sort =
            if sort == parent then
                Just ( Direct field, predicate field )

            else if sort == Named "List" [ parent ] then
                Just
                    (guarded field
                        [ Binder before list, Binder after list ]
                        (EPrim PAppend [ EVar before, ECtor "::" [ EVar child, EVar after ] ])
                    )

            else if sort == Named "Maybe" [ parent ] then
                Just (guarded field [] (ECtor "Just" [ EVar child ]))

            else
                Nothing
    in
    case Typing.ctorScheme prog ctor of
        Just scheme ->
            List.map2 (hypothesis (Typing.result scheme)) vars (Typing.arguments scheme)
                |> List.filterMap identity

        Nothing ->
            []

checkStructuralInduction :
    Elm.ArithmeticCache
    -> Program
    -> Typing.Context
    -> String
    -> Binder
    -> Formula
    -> List ( String, List String )
    -> List Theorem
    -> Maybe Theorem
checkStructuralInduction cache prog context typeName varName body ctorVars branchThms =
    case Typing.inductionConstructors prog typeName of
        Nothing ->
            Nothing

        Just ctors ->
            checkBranches cache prog context varName body ctors ctorVars branchThms Dict.empty

checkBranches :
    Elm.ArithmeticCache
    -> Program
    -> Typing.Context
    -> Binder
    -> Formula
    -> List Elm.CtorDecl
    -> List ( String, List String )
    -> List Theorem
    -> Assumptions
    -> Maybe Theorem
checkBranches cache prog context varName body ctors ctorVars thms accHyps =
    case ( ctors, ctorVars, thms ) of
        ( [], [], [] ) ->
            Just (make cache prog context accHyps (mkAll varName (tree body)))

        ( ctor :: restCtors, ( cName, vars ) :: restVars, (Theorem br) :: restThms ) ->
            let
                distinctVars = Set.size (Set.fromList vars) == List.length vars
                patternExpr = ECtor ctor.name (List.map EVar vars)
                expectedConcl = substFormula varName.name patternExpr body
                ihFormulas = inductionHypotheses prog varName body ctor.name vars |> List.map Tuple.second
                remainingHyps = List.foldl removeFormula br.assumptions ihFormulas
                varSet = Set.fromList vars
                leaks =
                    List.any (\h -> not (Set.isEmpty (Set.intersect varSet (formulaFreeVars h)))) (Dict.values remainingHyps)
                        || List.any (\v -> not (Elm.variable v) || (v /= varName.name && Set.member v (formulaFreeVars body))) vars
            in
            if cName == ctor.name && List.length vars == ctor.arity && distinctVars && sameTree br.conclusion (tree expectedConcl) && not leaks then
                checkBranches cache prog context varName body restCtors restVars restThms (Dict.union accHyps remainingHyps)
            else
                Nothing

        -- fallback-ok: Every constructor needs exactly one matching branch.
        _ ->
            Nothing

{-| Signed order survives translation only where the sums cannot wrap.
Formula checking also requires JS intermediates to have safe bounds.
-}
orderPreserved : Program -> IntAxiom -> Bool
orderPreserved prog ax =
    Num.translatesOrder prog.target (List.all (\e -> Elm.magnitudeBound prog.target e /= Nothing) (axiom ax).orderedSums)

checkedAxiom : Elm.ArithmeticCache -> Program -> IntAxiom -> Maybe Typing.Context
checkedAxiom cache prog ax =
    let
        law =
            axiom ax
    in
    if
        List.all (\e -> Elm.withinTermBudget e && Elm.isTotalExpr prog e) law.operands
            && orderPreserved prog ax
    then
        Typing.judge prog [] (List.map (\x -> ( x, law.sort )) law.operands)
            |> Result.andThen (\ctx -> checkFormulaWith cache False prog [ ctx ] law.formula)
            |> Result.toMaybe

    else
        Nothing

type alias Law =
    { orderedSums : List Expr, sort : Sort, operands : List Expr, formula : Formula }

intAxiomFormula : IntAxiom -> Formula
intAxiomFormula ax =
    (axiom ax).formula

holds : PrimOp -> Expr -> Expr -> Formula
holds op x y =
    FEq (EPrim op [ x, y ]) (EBool True)

{-| Keep each formula with its domain and totality requirements.
Successor steps require Int. Ordered addition alone does not imply discreteness.
-}
axiom : IntAxiom -> Law
axiom ax =
    let
        number = Restricted Elm.Numeric "number"
        totalOrder = Restricted (Elm.Lawful Elm.Ordered) "order"
        reflexive = Restricted (Elm.Lawful Elm.Equality) "equality"
        plus x y = EPrim PAdd [ x, y ]
        plain = Law []
        translate x y c = Law (if c == EInt 0 then [] else [ plus x c, plus y c ])
    in
    case ax of
        AxAddZeroRight x -> plain Typing.int [ x ] (FEq (EPrim PAdd [ x, EInt 0 ]) x)
        AxAddZeroLeft x -> plain Typing.int [ x ] (FEq (EPrim PAdd [ EInt 0, x ]) x)
        AxAddComm x y -> plain number [ x, y ] (FEq (plus x y) (EPrim PAdd [ y, x ]))
        AxAddAssoc x y z -> plain Typing.int [ x, y, z, plus x y, plus y z ] (FEq (EPrim PAdd [ plus x y, z ]) (EPrim PAdd [ x, plus y z ]))
        AxSubSelf x -> plain Typing.int [ x ] (FEq (EPrim PSub [ x, x ]) (EInt 0))
        AxSubAdd x y -> plain Typing.int [ x, y, EPrim PSub [ x, y ] ] (FEq (EPrim PAdd [ EPrim PSub [ x, y ], y ]) x)
        AxAddSub x y -> plain Typing.int [ x, y, plus x y ] (FEq (EPrim PSub [ plus x y, y ]) x)
        AxLeRefl x -> plain totalOrder [ x ] (holds PLe x x)
        AxLeTrans x y z -> plain (Generic "order") [ x, y, z ] (FImplies (FAnd (holds PLe x y) (holds PLe y z)) (holds PLe x z))
        AxLeAntisym x y -> plain totalOrder [ x, y ] (FImplies (FAnd (holds PLe x y) (holds PLe y x)) (FEq x y))
        AxLeAddMono x y c -> translate x y c Typing.int [ x, y, c, plus x c, plus y c ] (FImplies (holds PLe x y) (holds PLe (plus x c) (plus y c)))
        AxLeAddCancel x y c -> translate x y c Typing.int [ x, y, c, plus x c, plus y c ] (FImplies (holds PLe (plus x c) (plus y c)) (holds PLe x y))
        AxLtToLeSucc x y -> Law [ plus x (EInt 1) ] Typing.int [ x, y ] (FImplies (holds PLt x y) (FEq (EPrim PLe [ EPrim PAdd [ x, EInt 1 ], y ]) (EBool True)))
        AxLeSuccToLt x y -> Law [ plus x (EInt 1) ] Typing.int [ x, y ] (FImplies (FEq (EPrim PLe [ EPrim PAdd [ x, EInt 1 ], y ]) (EBool True)) (holds PLt x y))
        AxLtToLe x y -> plain (Generic "order") [ x, y ] (FImplies (holds PLt x y) (holds PLe x y))
        AxNotLeToGt x y -> plain totalOrder [ x, y ] (FImplies (FEq (EPrim PLe [ x, y ]) (EBool False)) (holds PLt y x))
        AxNotLtToLe x y -> plain totalOrder [ x, y ] (FImplies (FEq (EPrim PLt [ x, y ]) (EBool False)) (holds PLe y x))
        AxGtToLt x y -> plain totalOrder [ x, y ] (FEq (EPrim PGt [ x, y ]) (EPrim PLt [ y, x ]))
        AxGeToLe x y -> plain totalOrder [ x, y ] (FEq (EPrim PGe [ x, y ]) (EPrim PLe [ y, x ]))
        AxEqBoolTrue x y -> plain reflexive [ x, y ] (FImplies (holds PEq x y) (FEq x y))
        AxEqBoolFalse x y -> plain reflexive [ x, y ] (FImplies (FEq (EPrim PEq [ x, y ]) (EBool False)) (FNot (FEq x y)))
        AxEqBoolRefl x -> plain reflexive [ x ] (holds PEq x x)
        AxNotBool b -> plain Typing.bool [ b ] (FEq (EPrim PNot [ EPrim PNot [ b ] ]) b)

functionParams : Program -> Elm.FuncDecl -> Typing.Context
functionParams prog func =
    case Dict.get func.name prog.signatures of
        Just scheme ->
            List.map2 Tuple.pair func.params (Typing.arguments scheme) |> Dict.fromList

        Nothing ->
            Dict.fromList (List.map (\x -> ( x, Generic x )) func.params)

{-| Compute the exact LCF proof obligations required to certify a non-structural
recursive function `funcName` via `measureExpr`. Returns `Nothing` if `funcName`
is missing, has a mutual recursion cycle, mentions itself in `measureExpr`, or
has an escaping/under-applied self-reference.
-}
measureObligations : Program -> String -> Expr -> Maybe (List Formula)
measureObligations prog funcName measureExpr =
    measureObligationsWith (Elm.buildArithmeticCache prog) prog funcName measureExpr

measureObligationsIn : Environment -> String -> Expr -> Maybe (List Formula)
measureObligationsIn (Environment prog cache) funcName measureExpr =
    measureObligationsWith cache prog funcName measureExpr

measureObligationsWith : Elm.ArithmeticCache -> Program -> String -> Expr -> Maybe (List Formula)
measureObligationsWith cache prog funcName measureExpr =
    case Dict.get funcName prog.funcs of
        Nothing ->
            Nothing

        Just func ->
            let
                types =
                    functionParams prog func

                obligation ( extraVars, conds, callArgs ) =
                    let
                        newMeasure =
                            Elm.substMany (List.map2 Tuple.pair func.params callArgs) measureExpr

                        body =
                            List.foldr FImplies (FAnd (holds PLe (EInt 0) measureExpr) (holds PLt newMeasure measureExpr)) conds
                    in
                    bindAllWith cache prog types (func.params ++ extraVars) body
                        |> Result.map Tuple.second
                        |> Result.toMaybe

                sites _ =
                    -- A return edge via a lifted function is a mutual cycle, rejected below.
                    contractSites (\_ rhs -> rhs) Nothing funcName (List.length func.params) func []
                        |> Result.toMaybe
                        |> Maybe.andThen (List.foldr (obligation >> Maybe.map2 (::)) (Just []))
            in
            if Elm.hasMutualCycle prog func || not (Elm.dependenciesTotal prog func) || not (Elm.isTotalExpr prog measureExpr) || Set.member funcName (Elm.globals measureExpr) then
                Nothing

            else
                -- Admission covers every instance of the declaration.
                Typing.check prog (Dict.map (\_ -> Typing.rigid) types) measureExpr Typing.int
                    |> Result.toMaybe
                    |> Maybe.andThen sites

{-| Certify a non-structural recursive function as total (`isTotal = True`)
using opaque `Theorem` proofs discharging EVERY recursive call obligation
computed directly by `measureObligations`.
-}
admitMeasured : Environment -> String -> Expr -> List Theorem -> Maybe Environment
admitMeasured (Environment prog cache) funcName measureExpr proofThms =
    case ( Dict.get funcName prog.funcs, measureObligationsWith cache prog funcName measureExpr ) of
        ( Just func, Just obligations ) ->
            if List.length obligations == List.length proofThms && sameProgram prog proofThms && List.all identity (List.map2 closed obligations proofThms) then
                Just (structuralClosure (Just cache) (Elm.addFunc { func | isTotal = True } prog))

            else
                Nothing

        -- fallback-ok: Both a declaration and its exact obligations are mandatory.
        _ ->
            Nothing

contractSites : (String -> Expr -> Expr) -> Maybe Int -> String -> Int -> Elm.FuncDecl -> List Formula -> Result String (List ( List String, List Formula, List Expr ))
contractSites closure limit target arity caller conditions =
    let
        obligation ( vars, guards, args ) =
            ( vars, conditions ++ List.map (\( a, b ) -> FEq a b) guards, args )
    in
    Sites.collect closure limit target arity caller |> Result.map (List.map obligation)

{-| Replay an untrusted list of primitive LCF steps `(rule, premiseIndices)`
strictly through `Spec.step`. Returns the final opaque `Theorem`.
-}
replaySteps : Environment -> List ( Rule, List Int ) -> Maybe Theorem
replaySteps prog steps =
    replayStepsLoop prog steps Array.empty Nothing

replayStepsLoop : Environment -> List ( Rule, List Int ) -> Array Theorem -> Maybe Theorem -> Maybe Theorem
replayStepsLoop prog remaining table last =
    replayBudget 1048575 prog remaining table last

stepWork : Rule -> List Int -> List Theorem -> Int
stepWork rule idxs premises =
    let
        clamped t =
            let s = (metaOf t).size in
            if s < 1 then 1 else if s > 65537 then 65537 else s

        compareCost a b =
            if sameMeta a b then clamped a else 1
    in
    case ( rule, idxs, premises ) of
        ( RAndIntro, [ i, j ], [ Theorem a, Theorem b ] ) ->
            if i == j then 1 else compareCost a.conclusion b.conclusion
        ( RBoolCases _, [ i, j ], [ Theorem a, Theorem b ] ) ->
            if i == j then 1 else compareCost a.conclusion b.conclusion
        ( RModusPonens, _, [ Theorem imp, Theorem arg ] ) ->
            case bodyOf imp.conclusion of
                Given _ _ -> clamped arg.conclusion
                -- fallback-ok: Malformed modus ponens fails immediately in O(1).
                _ -> 1
        ( ROrElim, _, [ Theorem disj, Theorem l, Theorem r ] ) ->
            1 + clamped disj.conclusion + min (clamped l.conclusion) (clamped r.conclusion)
        ( RSubst _ _, _, [ _, Theorem body ] ) ->
            1 + clamped body.conclusion
        -- fallback-ok: Other rules perform O(1) tree checks or already bound their formula size.
        _ -> 1

replayBudget : Int -> Environment -> List ( Rule, List Int ) -> Array Theorem -> Maybe Theorem -> Maybe Theorem
replayBudget budget prog remaining table last =
    if budget <= 0 then
        Nothing
    else
        case remaining of
            [] -> last
            ( rule, idxs ) :: rest ->
                case lookupAll idxs table of
                    Nothing -> Nothing
                    Just prems ->
                        let cost = stepWork rule idxs prems in
                        if budget <= cost then Nothing
                        else
                            case step prog rule prems of
                                Just thm -> replayBudget (budget - cost) prog rest (Array.push thm table) (Just thm)
                                Nothing -> Nothing

{-| Pure boolean derivability predicate defined directly in terms of `replaySteps`:
True iff the primitive step list produces a closed `Theorem` matching `goal`.
-}
derives : Environment -> Formula -> List ( Rule, List Int ) -> Bool
derives prog goal steps =
    case prove prog goal steps of
        Just _ ->
            True

        Nothing ->
            False

prove : Environment -> Formula -> List ( Rule, List Int ) -> Maybe Theorem
prove prog goal steps =
    case replaySteps prog steps of
        Just thm ->
            if closed goal thm then
                Just thm

            else
                Nothing

        Nothing ->
            Nothing

lookupAll : List Int -> Array a -> Maybe (List a)
lookupAll idxs arr =
    List.foldr (\i acc -> Maybe.map2 (::) (Array.get i arr) acc) (Just []) idxs

formulaFreeVars : Formula -> Set String
formulaFreeVars formula =
    case formula of
        FTrue -> Set.empty
        FFalse -> Set.empty
        FEq a b -> Set.union (Elm.freeVars a) (Elm.freeVars b)
        FReach a b -> Set.union (Elm.freeVars a) (Elm.freeVars b)
        FEval a b -> Set.union (Elm.freeVars a) (Elm.freeVars b)
        FNot p -> formulaFreeVars p
        FAnd p q -> Set.union (formulaFreeVars p) (formulaFreeVars q)
        FOr p q -> Set.union (formulaFreeVars p) (formulaFreeVars q)
        FImplies p q -> Set.union (formulaFreeVars p) (formulaFreeVars q)
        FForAll x p -> Set.remove x.name (formulaFreeVars p)
        FExists x p -> Set.remove x.name (formulaFreeVars p)

substFormula : String -> Expr -> Formula -> Formula
substFormula target rep formula =
    substFormulaEnv (Dict.singleton target rep) formula

substFormulaEnv : Dict String Expr -> Formula -> Formula
substFormulaEnv env formula =
    materialize True (substTree identity env (tree formula))

substTree : (Sort -> Sort) -> Dict String Expr -> Tree -> Tree
substTree specialize env ((Tree _ body) as t) =
    let
        visit = substTree specialize env
        substE e = Elm.substMany (Dict.toList env) e
        under ctor original sub =
            let
                x = { original | sort = specialize original.sort }
                envWithout = Dict.remove x.name env
                envFree = Dict.values env |> List.foldl (\v acc -> Set.union (Elm.freeVars v) acc) Set.empty
            in
            if Set.member x.name envFree && not (Dict.isEmpty envWithout) then
                let
                    avoid = Set.union envFree (formulaFreeVars (materialize False sub)) |> Set.insert x.name
                    fresh = Elm.freshName avoid x.name
                in
                ctor { x | name = fresh } (substTree specialize (Dict.insert x.name (EVar fresh) envWithout) sub)
            else
                ctor x (substTree specialize envWithout sub)
    in
    case body of
        Twice p -> mkTwice (visit p)
        Both p q -> both (visit p) (visit q)
        Either p q -> mkEither (visit p) (visit q)
        Given p q -> mkGiven (materialize True (visit (tree p))) (visit q)
        All x p -> under mkAll x p
        Eq m a b -> mkEq (Maybe.map specialize m) (substE a) (substE b)
        Leaf (FReach a b) -> mkLeaf (FReach (substE a) (substE b))
        Leaf (FEval a b) -> mkLeaf (FEval (substE a) (substE b))
        Leaf (FNot p) -> mkLeaf (FNot (materialize True (visit (tree p))))
        Leaf (FExists x p) -> under (\v q -> mkLeaf (FExists v (materialize True q))) x (tree p)
        -- fallback-ok: Atomic leaves without expressions have no substitution targets.
        _ -> t

getAt : Int -> List a -> Maybe a
getAt n xs =
    if n < 0 then
        Nothing

    else
        case xs of
            [] ->
                Nothing

            x :: rest ->
                if n == 0 then
                    Just x

                else
                    getAt (n - 1) rest

formulaToString : Formula -> String
formulaToString formula =
    case formula of
        FTrue -> "True"
        FFalse -> "False"
        FEq a b -> Elm.exprToString a ++ " == " ++ Elm.exprToString b
        FReach a b -> Elm.exprToString a ++ " ↦* " ++ Elm.exprToString b
        FEval a b -> Elm.exprToString a ++ " ⇓ " ++ Elm.exprToString b
        FNot p -> "not (" ++ formulaToString p ++ ")"
        FAnd p q -> "(" ++ formulaToString p ++ " /\\ " ++ formulaToString q ++ ")"
        FOr p q -> "(" ++ formulaToString p ++ " \\/ " ++ formulaToString q ++ ")"
        FImplies p q -> "(" ++ formulaToString p ++ " => " ++ formulaToString q ++ ")"
        FForAll x p -> "(∀" ++ x.name ++ " : " ++ Typing.describe x.sort ++ ". " ++ formulaToString p ++ ")"
        FExists x p -> "(∃" ++ x.name ++ " : " ++ Typing.describe x.sort ++ ". " ++ formulaToString p ++ ")"
