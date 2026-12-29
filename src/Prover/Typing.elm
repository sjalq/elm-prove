module Prover.Typing exposing
    ( Context
    , Usage(..)
    , arguments
    , arrow
    , atom
    , bool
    , builtins
    , charge
    , check
    , checkGroup
    , constructors
    , ctorScheme
    , declarationError
    , describe
    , freeze
    , generalEnough
    , hasNumeric
    , inductionConstructors
    , infer
    , inhabited
    , int
    , judge
    , judgeChecked
    , judgeSorts
    , mapVariables
    , releaseVariables
    , result
    , rigid
    , specialize
    , specializeNumeric
    , substitute
    , typeName
    , validConstructors
    , validate
    , variables
    )

{-| First-order type checking for lowered Elm. Signatures are schemes, local
parameters are monomorphic, and every binding of a metavariable checks for
cycles. The same constraints are used for source checking and LCF rules.
-}

import Dict exposing (Dict)
import Prover.Coverage as Coverage
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..), Program, Requirement(..), Sort(..))
import Set exposing (Set)

type alias Context =
    Dict String Sort

atom : String -> Sort
atom name =
    Named name []

int : Sort
int =
    atom "Int"

bool : Sort
bool =
    atom "Bool"

arrow : Sort -> Sort -> Sort
arrow a b =
    Named "->" [ a, b ]

arguments : Sort -> List Sort
arguments sort =
    case sort of
        Named "->" [ a, b ] -> a :: arguments b

        -- fallback-ok: A non-arrow type has no further arguments.
        _ -> []

result : Sort -> Sort
result sort =
    case sort of
        Named "->" [ _, b ] -> result b

        -- fallback-ok: Stop at the result after removing arrows.
        _ -> sort

typeName : Sort -> String
typeName sort =
    case sort of
        Named name _ -> name

        Fields _ _ -> "Record"

        -- fallback-ok: Only named types supply a constructor family.
        _ -> ""

describe : Sort -> String
describe sort =
    case sort of
        Named "->" [ a, b ] -> "(" ++ describe a ++ " -> " ++ describe b ++ ")"

        Named name [] -> name

        Named name args -> name ++ "(" ++ String.join ", " (List.map describe args) ++ ")"

        Fields _ fields -> "{" ++ String.join ", " (List.map (\( k, t ) -> k ++ " : " ++ describe t) fields) ++ "}"

        Generic name -> name

        Restricted req name -> Elm.requirementName req ++ " " ++ name

        Rigid _ name -> name

constructors : Context
constructors =
    let
        ( a, b, c ) =
            ( Generic "a", Generic "b", Generic "c" )

        comparable =
            Restricted Ordered "a"

        ( list, maybe, outcome ) =
            ( Named "List" [ a ], Named "Maybe" [ a ], Named "Result" [ a, b ] )
    in
    Dict.fromList
        [ ( "$Dict", arrow (Named "List" [ Named "Pair" [ comparable, b ] ]) (Named "Dict.Dict" [ comparable, b ]) )
        , ( "$Set", arrow (Named "List" [ comparable ]) (Named "Set.Set" [ comparable ]) )
        , ( "$Array", arrow list (Named "Array.Array" [ a ]) )
        , ( "[]", list )
        , ( "::", arrow a (arrow list list) )
        , ( "Pair", arrow a (arrow b (Named "Pair" [ a, b ])) )
        , ( "Triple", arrow a (arrow b (arrow c (Named "Triple" [ a, b, c ]))) )
        , ( "Just", arrow a maybe )
        , ( "Nothing", maybe )
        , ( "Ok", arrow b outcome )
        , ( "Err", arrow a outcome )
        , ( "LT", atom "Order" )
        , ( "EQ", atom "Order" )
        , ( "GT", atom "Order" )
        ]

builtins : Context
builtins =
    let
        private t =
            case t of
                Named "Dict.Dict" [ a, b ] -> Named "List" [ Named "Pair" [ a, b ] ]

                Named "Set.Set" [ a ] -> Named "List" [ a ]

                Named "Array.Array" [ a ] -> Named "List" [ a ]

                Named "->" [ a, b ] -> arrow (private a) (private b)

                -- fallback-ok: Non-collection types keep their public representation.
                _ -> t

        add name signature acc =
            if List.any (\prefix -> String.startsWith prefix name) [ "Dict.", "Set.", "Array." ] then
                Dict.insert ("$" ++ name) (private signature) acc

            else
                acc
    in
    Dict.foldl add publicBuiltins publicBuiltins

publicBuiltins : Context
publicBuiltins =
    let
        ( a, b ) =
            ( Generic "a", Generic "b" )

        ( c, d ) =
            ( Generic "c", Generic "d" )

        ( number, comparable, element ) =
            ( Restricted Numeric "a", Restricted Ordered "a", Restricted Equality "a" )

        str =
            atom "String"

        list x =
            Named "List" [ x ]

        maybe x =
            Named "Maybe" [ x ]

        pair x y =
            Named "Pair" [ x, y ]

        array x =
            Named "Array.Array" [ x ]

        ( set, dict ) =
            ( Named "Set.Set" [ comparable ], Named "Dict.Dict" [ comparable, b ] )

        fn args output =
            List.foldr arrow output args

        ( prop, proof, steps ) =
            ( atom "Proof.Prop", atom "Proof.Proof", atom "Proof.Steps" )
    in
    Dict.fromList
        [ ( "Basics.identity", arrow a a )
        , ( "Basics.always", fn [ a, b ] a )
        , ( "Basics.not", arrow bool bool )
        , ( "Basics.negate", arrow number number )
        , ( "Basics.modBy", fn [ int, int ] int )
        , ( "Basics.compare", fn [ comparable, comparable ] (atom "Order") )
        , ( "Basics.min", fn [ comparable, comparable ] comparable )
        , ( "Basics.max", fn [ comparable, comparable ] comparable )
        , ( "Basics.abs", arrow number number )
        , ( "Debug.todo", arrow str a )
        , ( "Tuple.pair", fn [ a, b ] (pair a b) )
        , ( "Tuple.first", arrow (pair a b) a )
        , ( "Tuple.second", arrow (pair a b) b )
        , ( "Tuple.mapFirst", fn [ arrow a b, pair a c ] (pair b c) )
        , ( "Tuple.mapSecond", fn [ arrow b c, pair a b ] (pair a c) )
        , ( "Maybe.map", fn [ arrow a b, maybe a ] (maybe b) )
        , ( "Maybe.withDefault", fn [ a, maybe a ] a )
        , ( "Maybe.andThen", fn [ arrow a (maybe b), maybe a ] (maybe b) )
        , ( "Maybe.map2", fn [ fn [ a, b ] c, maybe a, maybe b ] (maybe c) )
        , ( "Maybe.map3", fn [ fn [ a, b, c ] d, maybe a, maybe b, maybe c ] (maybe d) )
        , ( "Result.mapError", fn [ arrow a c, Named "Result" [ a, b ] ] (Named "Result" [ c, b ]) )
        , ( "Result.map", fn [ arrow a b, Named "Result" [ c, a ] ] (Named "Result" [ c, b ]) )
        , ( "Result.map2", fn [ fn [ a, b ] c, Named "Result" [ d, a ], Named "Result" [ d, b ] ] (Named "Result" [ d, c ]) )
        , ( "Result.andThen", fn [ arrow a (Named "Result" [ c, b ]), Named "Result" [ c, a ] ] (Named "Result" [ c, b ]) )
        , ( "Result.toMaybe", arrow (Named "Result" [ a, b ]) (maybe b) )
        , ( "Result.withDefault", fn [ b, Named "Result" [ a, b ] ] b )
        , ( "List.repeat", fn [ int, a ] (list a) )
        , ( "List.map", fn [ arrow a b, list a ] (list b) )
        , ( "List.map2", fn [ fn [ a, b ] c, list a, list b ] (list c) )
        , ( "List.indexedMap", fn [ fn [ int, a ] b, list a ] (list b) )
        , ( "$List.indexedMapFrom", fn [ fn [ int, a ] b, int, list a ] (list b) )
        , ( "List.foldl", fn [ fn [ a, b ] b, b, list a ] b )
        , ( "List.foldr", fn [ fn [ a, b ] b, b, list a ] b )
        , ( "List.filter", fn [ arrow a bool, list a ] (list a) )
        , ( "List.filterMap", fn [ arrow a (maybe b), list a ] (list b) )
        , ( "List.concatMap", fn [ arrow a (list b), list a ] (list b) )
        , ( "List.concat", arrow (list (list a)) (list a) )
        , ( "List.append", fn [ list a, list a ] (list a) )
        , ( "List.length", arrow (list a) int )
        , ( "List.isEmpty", arrow (list a) bool )
        , ( "List.reverse", arrow (list a) (list a) )
        , ( "List.head", arrow (list a) (maybe a) )
        , ( "List.member", fn [ element, list element ] bool )
        , ( "List.all", fn [ arrow a bool, list a ] bool )
        , ( "List.any", fn [ arrow a bool, list a ] bool )
        , ( "List.take", fn [ int, list a ] (list a) )
        , ( "List.drop", fn [ int, list a ] (list a) )
        , ( "List.range", fn [ int, int ] (list int) )
        , ( "List.sort", arrow (list comparable) (list comparable) )
        , ( "List.sortBy", fn [ arrow a (Restricted Ordered "b"), list a ] (list a) )
        , ( "String.length", arrow str int )
        , ( "String.isEmpty", arrow str bool )
        , ( "String.fromInt", arrow int str )
        , ( "String.fromChar", arrow (atom "Char") str )
        , ( "String.join", fn [ str, list str ] str )
        , ( "String.concat", arrow (list str) str )
        , ( "String.contains", fn [ str, str ] bool )
        , ( "String.dropLeft", fn [ int, str ] str )
        , ( "String.startsWith", fn [ str, str ] bool )
        , ( "String.all", fn [ arrow (atom "Char") bool, str ] bool )
        , ( "Char.toCode", arrow (atom "Char") int )
        , ( "Char.fromCode", arrow int (atom "Char") )
        , ( "Set.empty", set )
        , ( "Set.singleton", arrow a set )
        , ( "Set.member", fn [ a, set ] bool )
        , ( "Set.insert", fn [ a, set ] set )
        , ( "Set.remove", fn [ a, set ] set )
        , ( "Set.union", fn [ set, set ] set )
        , ( "Set.diff", fn [ set, set ] set )
        , ( "Set.intersect", fn [ set, set ] set )
        , ( "Set.isEmpty", arrow set bool )
        , ( "Set.size", arrow set int )
        , ( "Set.fromList", arrow (list a) set )
        , ( "Set.toList", arrow set (list a) )
        , ( "Set.filter", fn [ arrow a bool, set ] set )
        , ( "Set.foldl", fn [ fn [ a, b ] b, b, set ] b )
        , ( "Dict.empty", dict )
        , ( "Dict.singleton", fn [ a, b ] dict )
        , ( "Dict.member", fn [ a, dict ] bool )
        , ( "Dict.isEmpty", arrow dict bool )
        , ( "Dict.get", fn [ a, dict ] (maybe b) )
        , ( "Dict.insert", fn [ a, b, dict ] dict )
        , ( "Dict.remove", fn [ a, dict ] dict )
        , ( "Dict.union", fn [ dict, dict ] dict )
        , ( "Dict.fromList", arrow (list (pair a b)) dict )
        , ( "Dict.toList", arrow dict (list (pair a b)) )
        , ( "Dict.values", arrow dict (list b) )
        , ( "Dict.keys", arrow dict (list a) )
        , ( "Dict.size", arrow dict int )
        , ( "Dict.filter", fn [ fn [ a, b ] bool, dict ] dict )
        , ( "Dict.map", fn [ fn [ a, b ] c, dict ] (Named "Dict.Dict" [ a, c ]) )
        , ( "Dict.foldl", fn [ fn [ a, b, c ] c, c, dict ] c )
        , ( "Array.empty", array a )
        , ( "Array.get", fn [ int, array a ] (maybe a) )
        , ( "Array.map", fn [ arrow a b, array a ] (array b) )
        , ( "Array.push", fn [ a, array a ] (array a) )
        , ( "Array.length", arrow (array a) int )
        , ( "Proof.equal", fn [ a, a ] prop )
        , ( "Proof.evaluates", fn [ a, a ] prop )
        , ( "Proof.true", prop )
        , ( "Proof.false", prop )
        , ( "Proof.implies", fn [ prop, prop ] prop )
        , ( "Proof.not", arrow prop prop )
        , ( "Proof.and", fn [ prop, prop ] prop )
        , ( "Proof.or", fn [ prop, prop ] prop )
        , ( "Proof.forAll", arrow (arrow a prop) prop )
        , ( "Proof.exists", arrow (arrow a prop) prop )
        , ( "Proof.claim", fn [ prop, steps ] proof )
        , ( "Proof.assume", fn [ prop, proof ] proof )
        , ( "Proof.when", fn [ bool, proof ] proof )
        , ( "Proof.trivial", proof )
        , ( "Proof.use", arrow a steps )
        , ( "Proof.rewrite", fn [ proof, steps ] steps )
        , ( "Proof.rewriteRev", fn [ proof, steps ] steps )
        , ( "Proof.byCases", fn [ bool, steps, steps ] steps )
        , ( "Proof.induct", arrow a steps )
        , ( "Proof.natInduct", fn [ int, steps, steps ] steps )
        , ( "Proof.split", fn [ steps, steps ] steps )
        , ( "Proof.left", arrow steps steps )
        , ( "Proof.right", arrow steps steps )
        , ( "Proof.compute", arrow int steps )
        , ( "Proof.discriminate", arrow proof steps )
        , ( "Proof.inject", fn [ int, proof, steps ] steps )
        , ( "Proof.simp", arrow (list proof) steps )
        , ( "Proof.refl", steps )
        , ( "Proof.auto", steps )
        , ( "Proof.omega", steps )
        , ( "Proof.impossible", steps )
        , ( "Proof.todo", steps )
        , ( "Proof.requires", fn [ bool, a ] proof )
        , ( "Proof.terminatesBy", fn [ a, int ] proof )
        ]

type Usage
    = Term
    | Script

type alias State =
    { usage : Usage
    , owner : String
    , next : Int
    , budget : Int
    , substitutions : Context
    , restrictions : Dict String ( String, Requirement )
    , constraints : List ( String, Requirement, Sort )
    , pendingRows : List Sort
    , rowDeps : Dict String (List Sort)
    , current : Context
    , numericGlobals : List Sort
    }

type alias Checked =
    Result String State

initial : State
initial =
    { usage = Term, owner = "", next = 0, budget = 524288, substitutions = Dict.empty, restrictions = Dict.empty, constraints = [], pendingRows = [], rowDeps = Dict.empty, current = Dict.empty, numericGlobals = [] }

mapVariables : (String -> Sort) -> Sort -> Sort
mapVariables =
    substitute Restricted

substitute : (Requirement -> String -> Sort) -> (String -> Sort) -> Sort -> Sort
substitute restrict f sort =
    case sort of
        Generic x -> f x

        Restricted req x ->
            case f x of
                Generic y -> restrict req y

                Rigid existing y ->
                    -- fallback-ok: An unconstrained rigid variable inherits the outer requirement.
                    Rigid (Just (Maybe.map (combine req) existing |> Maybe.withDefault req)) y

                concrete -> concrete

        Rigid _ _ -> sort

        Named name args -> Named name (List.map (substitute restrict f) args)

        Fields row fields ->
            let
                mapped = List.map (Tuple.mapSecond (substitute restrict f)) fields
                extend r =
                    if String.startsWith "!" r then
                        Fields (Just r) mapped
                    else
                        case f r of
                            Generic name -> Fields (Just name) mapped
                            Rigid Nothing name -> Fields (Just ("!" ++ name)) mapped
                            Fields tail extra ->
                                let combined = List.sortBy Tuple.first (mapped ++ extra)
                                in if Elm.fieldNamesUnique combined then Fields tail combined else atom "$invalid.duplicate record field"
                            -- fallback-ok: A nonrecord or constrained variable cannot provide an extension.
                            _ -> atom "$invalid.record row argument"
            in
            -- fallback-ok: Closed records need no row substitution.
            Maybe.map extend row |> Maybe.withDefault (Fields Nothing mapped)

freshen : String -> Sort -> Sort
freshen prefix =
    mapVariables (\x -> Generic (prefix ++ x))

rigid : Sort -> Sort
rigid =
    mapVariables (Rigid Nothing)

freeze : Set String -> Sort -> Sort
freeze names =
    mapVariables (\x -> if Set.member x names then Rigid Nothing x else Generic x)

{-| Charge occurrences, not unique variables. Traversing the substitution
graph first bounds both the copied tree and the scheme freshened at each use.
-}
charge : Context -> Int -> Int -> Sort -> Int
charge env depth left sort =
    chargeList env depth left [ sort ]

chargeList : Context -> Int -> Int -> List Sort -> Int
chargeList env depth left items =
    if depth <= 0 || left <= 0 then 0
    else
        case items of
            [] -> left
            sort :: rest ->
                let after = chargeList env depth (left - 1) rest in
                if after <= 0 then 0
                else
                    case sort of
                        Named _ args -> chargeList env (depth - 1) after args
                        Fields row fields ->
                            let
                                afterRow =
                                    case row |> Maybe.andThen (\r -> Dict.get r env) of
                                        Just (Restricted _ _) -> after
                                        Just t -> chargeList env (depth - 1) after [ t ]
                                        Nothing -> after
                            in
                            chargeList env (depth - 1) afterRow (List.map Tuple.second fields)
                        Generic x ->
                            case Dict.get x env of
                                Just (Restricted _ _) -> after
                                Just t -> chargeList env (depth - 1) after [ t ]
                                Nothing -> after
                        Restricted _ x ->
                            case Dict.get x env of
                                Just (Restricted _ _) -> after
                                Just t -> chargeList env (depth - 1) after [ t ]
                                Nothing -> after
                        Rigid _ _ -> after

resolve : Context -> Sort -> Result String Sort
resolve env sort =
    resolveWith Restricted env sort

validResolved : Sort -> Bool
validResolved sort =
    case sort of
        Named name args -> not (String.startsWith "$invalid." name) && List.all validResolved args

        Fields _ fs -> Elm.fieldNamesUnique fs && List.all (Tuple.second >> validResolved) fs

        -- fallback-ok: Variables carry no nested invalid record shape.
        _ -> True

resolveWith : (Requirement -> String -> Sort) -> Context -> Sort -> Result String Sort
resolveWith restrict env sort =
    let
        variable x =
            case Dict.get x env of
                Just (Restricted req y) -> Restricted req y
                Just t -> substitute restrict variable t
                Nothing -> Generic x
    in
    if charge env 512 65536 sort <= 0 then
        Err "Expanded type exceeds budget"
    else
        let resolved = substitute restrict variable sort in
        if validResolved resolved then Ok resolved
        else Err "Invalid record row or duplicate record field"

resolveBounded : (Requirement -> String -> Sort) -> Context -> Dict String ( String, Requirement ) -> Int -> Sort -> Result String ( Sort, Int )
resolveBounded restrict env restrictions budget sort =
    let
        variable x =
            case Dict.get x env of
                Just (Restricted req y) -> Restricted req y
                Just t -> substitute restrict variable t
                Nothing ->
                    case Dict.get x restrictions of
                        Just ( _, req ) -> restrict req x
                        Nothing -> Generic x
        finishBudget nextBudget =
            let resolved = substitute restrict variable sort in
            if validResolved resolved then Ok ( resolved, nextBudget )
            else Err "Invalid record row or duplicate record field"
    in
    if budget > 65536 then
        let rem = charge env 512 65536 sort in
        if rem <= 0 then Err "Expanded type exceeds budget" else finishBudget (budget - (65537 - rem))
    else
        let rem = charge env 512 budget sort in
        if rem <= 0 then Err "Expanded type exceeds budget" else finishBudget (rem - 1)

resolveAll : Context -> Context -> Result String Context
resolveAll sorts sub =
    Dict.foldl (\x t acc -> Result.map2 (Dict.insert x) (resolve sub t) acc) (Ok Dict.empty) sorts

openRowVars : Sort -> List String
openRowVars sort =
    let
        go s acc =
            case s of
                Fields (Just r) fs -> List.foldl (Tuple.second >> go) (if String.startsWith "!" r then acc else r :: acc) fs
                Fields Nothing fs -> List.foldl (Tuple.second >> go) acc fs
                Named _ args -> List.foldl go acc args
                -- fallback-ok: Variable leaves contain no row extensions.
                _ -> acc
    in
    go sort []

bindVar : String -> Sort -> State -> State
bindVar name t st =
    let
        constraints =
            case Dict.get name st.restrictions of
                Just ( owner, req ) -> ( owner, req, t ) :: st.constraints
                Nothing -> st.constraints
        pending =
            -- fallback-ok: An unreferenced variable wakes no dependent record rows.
            (if List.isEmpty (openRowVars t) then st.pendingRows else t :: st.pendingRows) ++ (Dict.get name st.rowDeps |> Maybe.withDefault [])
    in
    { st
        | substitutions = Dict.insert name t st.substitutions
        , restrictions = Dict.remove name st.restrictions
        , constraints = constraints
        , pendingRows = pending
        , rowDeps = Dict.remove name st.rowDeps
    }

{-| Keep implicit extensions distinct from their associated field variables.
-}
rowVar : State -> String
rowVar state =
    "?row:" ++ String.fromInt state.next

constrain : Requirement -> Sort -> State -> State
constrain req t state =
    { state | constraints = ( state.owner, req, t ) :: state.constraints }

owned : String -> String -> String
owned name reason =
    if name == "" || String.startsWith (name ++ ":") reason then
        reason

    else
        name ++ ": " ++ reason

foldVariables : (String -> Maybe Requirement -> a -> a) -> Sort -> a -> a
foldVariables add sort acc =
    case sort of
        Generic name -> add name Nothing acc

        Restricted req name -> add name (Just req) acc

        Named _ args -> List.foldl (foldVariables add) acc args

        Fields row fields ->
            -- fallback-ok: Closed and rigid rows bind no free row variable.
            List.foldl (Tuple.second >> foldVariables add) (Maybe.map (\x -> if String.startsWith "!" x then acc else add x Nothing acc) row |> Maybe.withDefault acc) fields

        Rigid _ _ -> acc

variables : Sort -> Set String
variables t =
    foldVariables (\x _ -> Set.insert x) t Set.empty

unify : Sort -> Sort -> State -> Checked
unify left right input =
    let
        collect name bound state =
            -- fallback-ok: A free variable has no additional constraint.
            Maybe.map (\req -> constrain req (Generic name) state) bound |> Maybe.withDefault state

        collected =
            List.foldl (foldVariables collect) input [ left, right ]
    in
    -- Constraints live in the state, never on substitution edges.
    resolveBounded (always Generic) collected.substitutions Dict.empty collected.budget left
        |> Result.andThen
            (\( a, b1 ) ->
                resolveBounded (always Generic) collected.substitutions Dict.empty b1 right
                    |> Result.andThen (\( b, b2 ) -> unifyResolved { collected | budget = b2 } ( a, b ))
            )

unifyTails : Sort -> Sort -> Maybe String -> List ( String, Sort ) -> Maybe String -> List ( String, Sort ) -> State -> Checked
unifyTails a b leftRow onlyLeft rightRow onlyRight state =
    let
        mismatch () = Err ("Type mismatch, expected " ++ describe a ++ " but found " ++ describe b)
        extend name tail extra st =
            resolveBounded Restricted st.substitutions Dict.empty st.budget (Fields tail extra)
                |> Result.andThen
                    (\( extension, b2 ) ->
                        if String.startsWith "!" name || Set.member name (variables extension) then Err "Incompatible or infinite record row"
                        else Ok (bindVar name extension { st | budget = b2 })
                    )
        closed name missing extra = if List.isEmpty missing then extend name Nothing extra state else mismatch ()
    in
    if leftRow == rightRow && List.isEmpty onlyLeft && List.isEmpty onlyRight then Ok state
    else if leftRow == rightRow then mismatch ()
    else
        case ( leftRow, rightRow ) of
            ( Just l, Just r ) ->
                if List.isEmpty onlyLeft && not (String.startsWith "!" l) then extend l rightRow onlyRight state
                else if List.isEmpty onlyRight then extend r leftRow onlyLeft state
                else extend l (Just (rowVar state)) onlyRight (next state) |> Result.andThen (extend r (Just (rowVar state)) onlyLeft)
            ( Just l, Nothing ) -> closed l onlyLeft onlyRight
            ( Nothing, Just r ) -> closed r onlyRight onlyLeft
            ( Nothing, Nothing ) -> mismatch ()

unifyResolved : State -> ( Sort, Sort ) -> Checked
unifyResolved state ( a, b ) =
    let
        mismatch () = Err ("Type mismatch, expected " ++ describe a ++ " but found " ++ describe b)
        rigidRow row var = if row == "!" ++ var then Ok state else mismatch ()
        bind name t = if Set.member name (variables t) then Err "Infinite type in expression" else Ok (bindVar name t state)
        rows leftRow xs rightRow ys =
            let
                ( first, second ) = ( Dict.fromList xs, Dict.fromList ys )
                onlyLeft = List.filter (\( k, _ ) -> not (Dict.member k second)) xs
                onlyRight = List.filter (\( k, _ ) -> not (Dict.member k first)) ys
                common key value acc =
                    case Dict.get key second of
                        Just other -> acc |> Result.andThen (unify value other)
                        Nothing -> acc
            in
            if Dict.size first /= List.length xs || Dict.size second /= List.length ys then Err "Duplicate record field"
            else Dict.foldl common (unifyTails a b leftRow onlyLeft rightRow onlyRight state) first
    in
    case ( a, b ) of
        ( Generic x, Generic y ) -> if x == y then Ok state else bind x b
        ( Generic x, t ) -> bind x t
        ( t, Generic x ) -> bind x t
        ( Rigid r1 x, Rigid r2 y ) -> if r1 == r2 && x == y then Ok state else mismatch ()
        ( Fields (Just row) [], Rigid Nothing var ) -> rigidRow row var
        ( Rigid Nothing var, Fields (Just row) [] ) -> rigidRow row var
        ( Named x [], Named y [] ) -> if x == y then Ok state else mismatch ()
        ( Named x xs, Named y ys ) ->
            if x == y && List.length xs == List.length ys then
                List.foldl (\( u, v ) res -> res |> Result.andThen (unify u v)) (Ok state) (List.map2 Tuple.pair xs ys)
            else mismatch ()
        ( Fields oa xs, Fields ob ys ) -> rows oa xs ob ys
        -- fallback-ok: Unmatched type shapes cannot unify.
        _ -> mismatch ()

fresh : State -> Sort
fresh state =
    Generic ("?" ++ String.fromInt state.next)

next : State -> State
next state =
    { state | next = state.next + 1 }

instantiate : State -> Sort -> Sort
instantiate state =
    freshen ("?" ++ String.fromInt state.next ++ ":")

schemeFor : Context -> Context -> String -> Maybe Sort
schemeFor table core name =
    case Dict.get name table of
        Just t -> Just t

        Nothing -> Dict.get name core

lookup : Context -> String -> Sort -> State -> Checked
lookup table name expected state =
    case schemeFor table builtins name of
        Just t ->
            if state.usage == Term && Dict.member name builtins && result t == atom "Proof.Proof" then
                Err (name ++ " outside a supported proof declaration")

            else
                let
                    recorded =
                        if hasNumeric t then
                            { state | numericGlobals = expected :: state.numericGlobals }

                        else
                            state
                in
                unify expected (instantiate recorded t) (next recorded)

        Nothing -> Err ("Unresolved identifier " ++ name)

ctorScheme : Program -> String -> Maybe Sort
ctorScheme prog =
    schemeFor prog.constructors constructors

inductionConstructors : Program -> String -> Maybe (List Elm.CtorDecl)
inductionConstructors prog name =
    let
        checked decl =
            if List.all (\ctor -> ctorScheme prog ctor.name /= Nothing) decl.ctors then
                Just decl.ctors

            else
                Nothing
    in
    Dict.get name prog.types |> Maybe.andThen checked

{-| Pattern typing uses the same constructor scheme as expression typing.
The irrefutable names it introduces are fresh within the arm.
-}
patternContext : Program -> Pattern -> Sort -> Context -> State -> Result String ( Context, State )
patternContext prog pat expected vars state =
    let
        bind x context st =
            if not (Elm.variable x) || Dict.member x context then
                Err ("Invalid or duplicate pattern binding " ++ x)

            else
                Ok ( Dict.insert x expected context, st )

        literal t =
            unify expected t state |> Result.map (Tuple.pair vars)
    in
    case pat of
        PWild -> Ok ( vars, state )

        PVar name -> bind name vars state

        PBool _ -> literal bool

        PInt n ->
            if Elm.isSafeInt n then
                literal int

            else
                Err "Integer pattern outside the exact range"

        PString s ->
            if Elm.validString s then literal (atom "String") else Err "Invalid Unicode scalar"

        PChar c ->
            if Elm.validScalar c then literal (atom "Char") else Err "Invalid Unicode scalar"

        PUnit -> literal (atom "Unit")

        PAs inner x -> patternContext prog inner expected vars state |> Result.andThen (\( more, st ) -> bind x more st)

        PRecord fields ->
            if not (Elm.fieldNamesUnique fields) then
                Err "Duplicate field in record pattern"

            else
                List.foldl
                    (\( k, v ) acc ->
                        acc
                            |> Result.andThen
                                (\( env, st ) ->
                                    unify expected (Fields (Just (rowVar st)) [ ( k, fresh st ) ]) (next st)
                                        |> Result.andThen (patternContext prog (PVar v) (fresh st) env)
                                )
                    )
                    (Ok ( vars, state ))
                    fields

        PCtor name ps ->
            case ctorScheme prog name of
                Nothing ->
                    if List.member name [ "True", "False" ] then
                        Err ("Pattern arity mismatch for " ++ name)

                    else
                        Err ("Unknown pattern constructor " ++ name)

                Just scheme ->
                    let
                        sort =
                            instantiate state scheme

                        fields =
                            arguments sort
                    in
                    if List.length fields /= List.length ps then
                        Err ("Pattern arity mismatch for " ++ name)

                    else
                        List.foldl
                            (\( p, t ) acc -> acc |> Result.andThen (\( env, st ) -> patternContext prog p t env st)
                            )
                            (unify expected (result sort) (next state) |> Result.map (Tuple.pair vars))
                            (List.map2 Tuple.pair ps fields)

checkPatterns : Program -> List Pattern -> State -> Checked
checkPatterns prog patterns checked =
    let
        family tag =
            if List.member tag [ "$Set", "$Dict", "$Array" ] then
                Just [ { name = tag, arity = 1 } ]

            else if List.member tag [ "True", "False" ] then
                Dict.get "Bool" prog.types |> Maybe.map .ctors

            else
                ctorScheme prog tag |> Maybe.andThen (\scheme -> Dict.get (typeName (result scheme)) prog.types) |> Maybe.map .ctors
    in
    Coverage.check family patterns |> Result.map (always checked)

type alias Scheme =
    { sort : Sort, quantified : Set String, unquantified : Set String }

type alias Scope =
    Dict String Scheme

monomorphic : Context -> Scope
monomorphic =
    Dict.map (\_ t -> Scheme t Set.empty (variables t))

{-| Only a let definition generalizes. Variables shared with an enclosing
binding or with the monomorphic recursive declaration remain fixed.
-}
generalize : Program -> Scope -> Sort -> State -> Result String ( State, Scheme )
generalize prog locals sort state =
    finishStep prog state
        |> Result.andThen
            (\st ->
                let
                    allFree =
                        Dict.foldl (\_ scheme -> Set.union scheme.unquantified)
                            (Dict.foldl (\_ t -> Set.union (variables t)) Set.empty st.current)
                            locals

                    resolveFree name acc =
                        acc
                            |> Result.andThen
                                (\( fixed, b ) ->
                                    resolveBounded Restricted st.substitutions st.restrictions b (Generic name)
                                        |> Result.map (\( resolved, b2 ) -> ( Set.union fixed (variables resolved), b2 ))
                                )
                in
                resolveBounded Restricted st.substitutions st.restrictions st.budget sort
                    |> Result.andThen
                        (\( resolved, b1 ) ->
                            Set.foldl resolveFree (Ok ( Set.empty, b1 )) allFree
                                |> Result.map
                                    (\( fixed, b2 ) ->
                                        let
                                            vars = variables resolved
                                            quantified = Set.diff vars fixed
                                        in
                                        ( { st | budget = b2 }, Scheme resolved quantified (Set.intersect vars fixed) )
                                    )
                        )
            )

expression : Program -> Scope -> Expr -> Sort -> State -> Checked
expression prog locals expr expected state =
    let
        go =
            expression prog locals

        shadows x =
            not (Dict.isEmpty state.current) && not (String.startsWith "$" x) && Dict.member x locals

        one =
            fresh state

        st =
            next state

        two =
            fresh st

        checkArgs values sorts res =
            if List.length values /= List.length sorts then
                Err "Invalid operand count"

            else
                List.foldl (\( value, t ) acc -> acc |> Result.andThen (go value t)) res (List.map2 Tuple.pair values sorts)

        literal t =
            unify expected t state

        record row fs =
            let
                ( revFields, nextState ) =
                    List.foldl (\( k, _ ) ( acc, cur ) -> ( ( k, fresh cur ) :: acc, next cur )) ( [], st ) fs
                fields = List.reverse revFields
            in
            if not (Elm.fieldNamesUnique fs) then
                Err "Duplicate record field"

            else
                unify expected (Fields row (List.sortBy Tuple.first fields)) nextState
                    |> checkArgs (List.map Tuple.second fs) (List.map Tuple.second fields)
    in
    case expr of
        EInt n ->
            if Elm.isSafeInt n then
                Ok (constrain Numeric expected state)

            else
                Err "Integer outside the exact range"

        EWide _ ->
            if Elm.isTotalExpr prog expr then
                literal int

            else
                Err "Invalid native integer"

        EBool _ -> literal bool

        EUnit -> literal (atom "Unit")

        EChar c ->
            if Elm.validScalar c then literal (atom "Char") else Err "Invalid Unicode scalar"

        EString s ->
            if Elm.validString s then literal (atom "String") else Err "Invalid Unicode scalar"

        EGlobal name ->
            case Dict.get name state.current of
                Just self -> literal self

                Nothing -> lookup prog.signatures name expected state

        EVar x ->
            case Dict.get x locals of
                Just scheme ->
                    let
                        instance v =
                            if Set.member v scheme.quantified then
                                instantiate state (Generic v)

                            else
                                Generic v
                    in
                    if not (Elm.variable x) || Dict.member x prog.funcs then
                        Err ("Invalid variable name " ++ x)

                    else if Set.isEmpty scheme.quantified then
                        literal scheme.sort

                    else
                        unify expected (mapVariables instance scheme.sort) st

                Nothing -> Err ("Unbound variable " ++ x)

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    Elm.listSpine expr

                list =
                    Named "List" [ one ]
            in
            List.foldl (\e acc -> acc |> Result.andThen (go e one)) (unify expected list st) items
                |> Result.andThen (go tail list)

        ECtor name args ->
            case ctorScheme prog name of
                Nothing -> Err ("Unknown constructor " ++ name)

                Just scheme ->
                    let
                        sort =
                            instantiate state scheme
                    in
                    unify expected (result sort) st
                        |> checkArgs args (arguments sort)

        ERecord fields -> record Nothing fields

        EAccess base field -> go base (Fields (Just (rowVar state)) [ ( field, expected ) ]) st

        EUpdate base fields -> record (Just (rowVar state)) fields |> Result.andThen (go base expected)

        ELam x body ->
            if shadows x then
                Err ("Duplicate or shadowing lambda parameter " ++ x)

            else if Elm.variable x then
                unify expected (arrow one two) (next st)
                    |> Result.andThen (expression prog (Dict.insert x (Scheme one Set.empty (variables one)) locals) body two)

            else
                Err ("Invalid lambda binder " ++ x)

        EApp f arg -> go f (arrow one expected) st |> Result.andThen (go arg one)

        ELet x signature rhs body ->
            let
                ascribe checked =
                    case signature of
                        Nothing -> Ok checked

                        Just declared ->
                            if validate prog declared then
                                unify one (instantiate checked declared) (next checked)
                                    |> Result.mapError (\reason -> "Local signature for " ++ x ++ ": " ++ reason)

                            else
                                Err ("Invalid local signature for " ++ x)

                define checked scheme =
                    let
                        protect v =
                            if Set.member v scheme.quantified then
                                Generic v

                            else
                                Rigid Nothing ("captured:" ++ v)

                        valid =
                            case signature of
                                Nothing -> True

                                Just declared -> generalEnough prog (mapVariables protect scheme.sort) declared
                    in
                    if valid then
                        expression prog (Dict.insert x scheme locals) body expected checked

                    else
                        Err ("Local signature generalizes a captured variable in " ++ x)
            in
            if shadows x then
                Err ("Duplicate or shadowing let binding " ++ x)

            else if Elm.variable x then
                go rhs one st
                    |> Result.andThen ascribe
                    |> Result.andThen
                        (\checked ->
                            generalize prog locals one checked
                                |> Result.mapError (\reason -> "Local signature for " ++ x ++ ": " ++ reason)
                                |> Result.andThen (\( nextState, scheme ) -> define nextState scheme)
                        )

            else
                Err ("Invalid let binder " ++ x)

        EIf c t f -> go c bool state |> Result.andThen (go t expected) |> Result.andThen (go f expected)

        ECase scrut arms ->
            let
                arm ( pat, body ) acc =
                    acc
                        |> Result.andThen (patternContext prog pat one Dict.empty)
                        |> Result.andThen
                            (\( vars, s ) ->
                                if List.any shadows (Dict.keys vars) then
                                    Err "Duplicate or shadowing pattern variable"

                                else
                                    expression prog (Dict.union (monomorphic vars) locals) body expected s
                            )
            in
            if List.isEmpty arms then
                Err "Empty case expression"

            else
                List.foldl arm (go scrut one st) arms
                    |> Result.andThen (checkPatterns prog (List.map Tuple.first arms))

        EPrim op args ->
            let
                prim input output arity start =
                    checkArgs args (List.repeat arity input) (unify expected output start)
            in
            if List.member op [ PAdd, PSub, PMul ] then
                prim expected expected 2 (constrain Numeric expected state)

            else if List.member op [ PLt, PLe, PGt, PGe ] then
                prim one bool 2 (constrain Ordered one st)

            else if List.member op [ PEq, PNeq ] then
                prim one bool 2 (constrain Equality one st)

            else if List.member op [ PAnd, POr ] then
                prim bool bool 2 state

            else if List.member op [ PModBy, PIntDiv ] then
                prim int int 2 state

            else
                case op of
                    PNot -> prim bool bool 1 state

                    PNeg -> prim expected expected 1 (constrain Numeric expected state)

                    PStrLen -> prim (atom "String") int 1 state

                    PAppend -> prim one one 2 (constrain Appendable one st)

                    -- fallback-ok: Unsupported primitives have no inferred type.
                    _ -> Err "Unsupported primitive"

{-| Every application must check its arguments. The constructor schemes
are shared by the whole family and need only one visit, including cycles.
-}
supportsComparison : Program -> Bool -> Bool -> Sort -> Bool
supportsComparison prog ordered lawful sort =
    let
        instantiateCtor args scheme =
            case result scheme of
                Named _ params ->
                    let
                        mapping = List.map2 (\p a -> ( describe p, a )) params args |> Dict.fromList
                    in
                    -- fallback-ok: Unmapped variables stay intact.
                    List.map (mapVariables (\x -> Dict.get x mapping |> Maybe.withDefault (Generic x))) (arguments scheme)
                -- fallback-ok: Malformed constructor schemes keep their uninstantiated arguments.
                _ -> arguments scheme

        members name args =
            -- fallback-ok: Builtin types are represented by their arguments.
            Dict.get name prog.types |> Maybe.map .ctors |> Maybe.withDefault [] |> List.filterMap (\ctor -> ctorScheme prog ctor.name) |> List.concatMap (instantiateCtor args)

        go seen pending =
            case pending of
                [] -> True
                (Rigid bound _) :: rest ->
                    let
                        isLawful = Maybe.map (\b -> sourceBound b /= b) bound == Just True
                        src = Maybe.map sourceBound bound
                    in
                    if (not lawful || isLawful) && (List.member src [ Just Numeric, Just Ordered, Just OrderedAppend ] || (not ordered && List.member src [ Just Equality, Just EqualityAppend ])) then
                        go seen rest
                    else
                        False
                (Named "->" _) :: _ -> False
                (Fields row fs) :: rest ->
                    if not ordered && row == Nothing then
                        go seen (List.map Tuple.second fs ++ rest)
                    else
                        False
                (Named name args) :: rest ->
                    if String.startsWith "$invalid." name || (ordered && not (List.member name [ "Int", "Char", "String", "List", "Pair", "Triple" ])) then
                        False
                    else if ordered || Set.member name seen then
                        go seen (args ++ rest)
                    else
                        go (Set.insert name seen) (args ++ members name args ++ rest)
                -- fallback-ok: Constraints on free variables are propagated by finish.
                _ :: rest -> go seen rest
    in
    go Set.empty [ sort ]

{-| A source constraint describes a legal operation. A kernel law may
additionally require a domain excluding unordered or non-finite values.
Keep that obligation until instantiation, including under type constructors.
-}
sourceBound : Requirement -> Requirement
sourceBound req =
    case req of
        Lawful bound -> bound

        -- fallback-ok: Source requirements already describe the operation.
        _ -> req

combine : Requirement -> Requirement -> Requirement
combine first second =
    let
        a =
            sourceBound first

        b =
            sourceBound second

        bound =
            intersect a b
    in
    if first == a && second == b then
        bound

    else
        Lawful bound

intersect : Requirement -> Requirement -> Requirement
intersect a b =
    let
        has options =
            List.member a options || List.member b options
    in
    if has [ Numeric ] then
        Numeric

    else if has [ Appendable, OrderedAppend, EqualityAppend ] then
        if has [ Ordered, OrderedAppend ] then
            OrderedAppend

        else if has [ Equality, EqualityAppend ] then
            EqualityAppend

        else
            Appendable

    else if has [ Ordered ] then
        Ordered

    else
        Equality

finishStep : Program -> State -> Result String State
finishStep prog state =
    let
        remember owner name req restrictions =
            case Dict.get name restrictions of
                Just ( existingOwner, existing ) -> Dict.insert name ( existingOwner, combine req existing ) restrictions
                Nothing -> Dict.insert name ( owner, req ) restrictions

        propagate owner req =
            -- fallback-ok: Unconstrained leaves inherit only the enclosing requirement.
            foldVariables (\name bound -> remember owner name (Maybe.map (combine req) bound |> Maybe.withDefault req))

        requiresAppend req = List.member req [ Appendable, OrderedAppend, EqualityAppend ]

        boundOf t =
            case t of
                Rigid bound _ -> bound
                -- fallback-ok: Concrete types have no variable bound.
                _ -> Nothing

        compareType owner lawful bound message t restrictions =
            if supportsComparison prog (bound == Ordered) lawful t then
                Ok (propagate owner (if lawful then Lawful bound else bound) t restrictions)
            else Err message

        apply owner requested t restrictions =
            let
                req = sourceBound requested
                lawful = req /= requested
            in
            case t of
                Generic name -> Ok (remember owner name requested restrictions)
                Restricted existing name ->
                    let pair = [ sourceBound existing, req ] in
                    if List.member Numeric pair && List.any requiresAppend pair then Err "Numbers cannot be appended"
                    else Ok (remember owner name (combine existing requested) restrictions)
                -- fallback-ok: Concrete types must satisfy every requested constraint.
                _ ->
                    if req == Numeric && t /= int && not (boundOf t == Just (Lawful Numeric) || (not lawful && boundOf t == Just Numeric)) then
                        Err ("Type mismatch, expected a number but found " ++ describe t)
                    else if requiresAppend req && not (List.member (typeName t) [ "String", "List" ] || Maybe.map (sourceBound >> requiresAppend) (boundOf t) == Just True) then
                        Err "Only strings and lists can be appended"
                    else if List.member req [ Ordered, OrderedAppend ] then
                        compareType owner lawful Ordered "Invalid ordering on a non-comparable type" t restrictions
                    else if List.member req [ Equality, EqualityAppend ] then
                        compareType owner lawful Equality "Elm equality is undefined for functions or unconstrained values" t restrictions
                    else Ok restrictions

        checkOne ( owner, req, t ) acc =
            acc
                |> Result.andThen
                    (\st ->
                        resolveBounded Restricted st.substitutions st.restrictions st.budget t
                            |> Result.andThen
                                (\( v, b2 ) ->
                                    apply owner req v st.restrictions
                                        |> Result.map
                                            (\r ->
                                                let
                                                    newlyRestricted k depRows rows =
                                                        if Dict.member k r && not (Dict.member k st.restrictions) then depRows ++ rows else rows
                                                in
                                                { st | restrictions = r, budget = b2, pendingRows = if Dict.isEmpty st.rowDeps then st.pendingRows else Dict.foldl newlyRestricted st.pendingRows st.rowDeps }
                                            )
                                )
                            |> Result.mapError (owned owner)
                    )

        -- fallback-ok: First dependent record starts the list for an open row variable.
        registerRow resolved r deps = Dict.insert r (resolved :: (Dict.get r deps |> Maybe.withDefault [])) deps

        checkRow t acc =
            acc
                |> Result.andThen
                    (\st ->
                        resolveBounded Restricted st.substitutions st.restrictions st.budget t
                            |> Result.map (\( resolved, b2 ) -> { st | budget = b2, rowDeps = List.foldl (registerRow resolved) st.rowDeps (openRowVars resolved) })
                    )

        drained = { state | constraints = [], pendingRows = [] }
    in
    finishConstraints checkOne state.constraints (Ok drained)
        |> Result.andThen (\st -> List.foldl checkRow (Ok { st | pendingRows = [] }) (state.pendingRows ++ st.pendingRows))

finishConstraints : (a -> Result String State -> Result String State) -> List a -> Result String State -> Result String State
finishConstraints step xs acc =
    List.foldl step acc xs

finish : Program -> State -> Result String Context
finish prog state =
    finishStep prog state
        |> Result.map (\st -> Dict.foldl (\k ( _, req ) -> Dict.insert k (Restricted req k)) st.substitutions st.restrictions)

hasNumeric : Sort -> Bool
hasNumeric sort =
    case sort of
        Restricted req _ -> sourceBound req == Numeric
        Rigid (Just req) _ -> sourceBound req == Numeric
        Named _ args -> List.any hasNumeric args
        Fields _ fs -> List.any (Tuple.second >> hasNumeric) fs
        -- fallback-ok: Plain generics and unconstrained rigids carry no numeric bound.
        _ -> False

specializeNumeric : Sort -> Sort
specializeNumeric =
    substitute (\req name -> if sourceBound req == Numeric then int else Restricted req name) Generic

{-| Reconcile independently inferred premise contexts and a set of
same-scope term constraints. An open judgment records every variable
dependency, including those no longer printed in its conclusion.
-}
judge : Program -> List Context -> List ( Expr, Sort ) -> Result String Context
judge =
    judgeChecked False

judgeChecked : Bool -> Program -> List Context -> List ( Expr, Sort ) -> Result String Context
judgeChecked rejectPolyGlobals prog contexts terms =
    judgeSorts rejectPolyGlobals prog contexts terms [] |> Result.map Tuple.first

judgeSorts : Bool -> Program -> List Context -> List ( Expr, Sort ) -> List ( String, Sort ) -> Result String ( Context, Dict String Sort )
judgeSorts rejectPolyGlobals prog contexts terms queries =
    if List.all (Tuple.first >> Elm.withinTermBudget) terms then
        solveWith rejectPolyGlobals instantiate prog contexts terms
            |> Result.andThen (\( ctx, sub ) -> resolveAll (Dict.fromList queries) sub |> Result.map (Tuple.pair ctx))
    else
        Err "Expression exceeds the checked budget"

checkNoPolyGlobals : List Sort -> Context -> Result String Context
checkNoPolyGlobals globals sub =
    List.foldl
        (\t acc ->
            acc |> Result.andThen (\_ -> resolve sub t |> Result.andThen (\v -> if hasNumeric v then Err "Polymorphic numeric global cannot rely on native wrapping" else Ok sub))
        )
        (Ok sub)
        globals

mergeContexts : (State -> Sort -> Sort) -> List Context -> Checked
mergeContexts adapt contexts =
    let merge ctx res = res |> Result.andThen (\st -> Dict.foldl (\x t acc -> acc |> Result.andThen (unify (Generic ("@" ++ x)) (adapt st t))) (Ok (next st)) ctx) in
    List.foldl merge (Ok initial) contexts

checkTerms : Program -> Scope -> List ( Expr, Sort ) -> State -> Checked
checkTerms prog scope terms state =
    List.foldl (\( term, sort ) acc -> acc |> Result.andThen (expression prog scope term sort)) (Ok state) terms

solveWith : Bool -> (State -> Sort -> Sort) -> Program -> List Context -> List ( Expr, Sort ) -> Result String ( Context, Context )
solveWith rejectPolyGlobals adapt prog contexts terms =
    let
        names = List.foldl (\( expr, _ ) acc -> Set.union (Elm.freeVars expr) acc) (Set.fromList (List.concatMap Dict.keys contexts)) terms |> Set.filter Elm.variable
        scope = Set.foldl (\x -> Dict.insert x (Generic ("@" ++ x))) Dict.empty names
        solved = mergeContexts adapt contexts |> Result.andThen (checkTerms prog (monomorphic scope) terms)
        finished =
            if rejectPolyGlobals then solved |> Result.andThen (\st -> finish prog st |> Result.andThen (\sub -> checkNoPolyGlobals st.numericGlobals sub))
            else solved |> Result.andThen (finish prog)
    in
    finished |> Result.andThen (\sub -> resolveAll scope sub |> Result.map (\ctx -> ( ctx, sub )))

{-| Rigid variables enforce the declared scope during inference. They
are never serialized or exposed in a binder.
-}
releaseVariables : Sort -> Sort
releaseVariables =
    releaseWith ""

releaseWith : String -> Sort -> Sort
releaseWith prefix t =
    case t of
        Rigid Nothing x -> Generic (prefix ++ x)
        Rigid (Just req) x -> Restricted req (prefix ++ x)
        Named tag args -> Named tag (List.map (releaseWith prefix) args)
        Fields row fields -> Fields (Maybe.map (\x -> if String.startsWith "!" x then prefix ++ String.dropLeft 1 x else x) row) (List.map (Tuple.mapSecond (releaseWith prefix)) fields)
        -- fallback-ok: Non-rigid types need no variable release.
        _ -> t

rigidVars : Sort -> Set String
rigidVars sort =
    case sort of
        Rigid _ name -> Set.singleton name
        Named _ args -> List.foldl (rigidVars >> Set.union) Set.empty args
        Fields (Just row) fs -> List.foldl (Tuple.second >> rigidVars >> Set.union) (if String.startsWith "!" row then Set.singleton (String.dropLeft 1 row) else Set.empty) fs
        Fields Nothing fs -> List.foldl (Tuple.second >> rigidVars >> Set.union) Set.empty fs
        -- fallback-ok: Only rigid variables and rigid rows belong to the judgment scope.
        _ -> Set.empty

freshenAvoid : Set String -> List Sort -> (Sort -> Sort)
freshenAvoid avoid sorts =
    let
        present = List.foldl (\t -> Set.union (variables t)) Set.empty sorts
        assign name ( used, acc ) =
            let freshId = Elm.freshName used name
            in ( Set.insert freshId used, Dict.insert name freshId acc )
        mapping = Set.foldl assign ( Set.union avoid present, Dict.empty ) (Set.intersect avoid present) |> Tuple.second
    in
    if Dict.isEmpty mapping then identity
    -- fallback-ok: Non-colliding variables retain their names.
    else mapVariables (\x -> Generic (Dict.get x mapping |> Maybe.withDefault x))

{-| A type substitution applies simultaneously to the context and remaining
statement. A hypothesis may contain fixed type variables and stays monomorphic.
-}
specialize : Bool -> Set String -> Program -> Context -> Sort -> Expr -> Result String ( Context, Sort -> Sort )
specialize polymorphic bodyVars prog context sort term =
    if not (Elm.withinTermBudget term) then
        Err "Expression exceeds the checked budget"
    else if not polymorphic then
        judge prog [ context ] [ ( term, rigid sort ) ] |> Result.map (\ctx -> ( ctx, identity ))
    else
        let
            allVars = Dict.foldl (\_ t -> Set.union (rigidVars t)) (variables sort) context
            external = Set.diff bodyVars allVars
            apply ( ctx0, sub ) =
                let varMap = Set.foldl (\name -> Dict.insert name (Generic ("inst:" ++ name))) Dict.empty allVars
                in resolveAll varMap sub
                    |> Result.map
                        (\res0 ->
                            let
                                rename = freshenAvoid external (Dict.values ctx0 ++ Dict.values res0)
                                resolved = Dict.map (\_ -> rename) res0
                            in
                            -- fallback-ok: Variables outside the quantified scope keep their identities.
                            ( Dict.map (\_ -> rename) ctx0, mapVariables (\x -> Dict.get x resolved |> Maybe.withDefault (Generic x)) )
                        )
        in
        solveWith False (\st -> instantiate st >> releaseWith "inst:") prog [ context ] [ ( term, freshen "inst:" sort ) ] |> Result.andThen apply

infer : Program -> Context -> Expr -> Result String Sort
infer prog vars expr =
    let
        used =
            Dict.foldl (\_ t -> Set.union (variables t)) Set.empty vars
    in
    expression prog (monomorphic (Dict.map (\_ t -> rigid t) vars)) expr (Generic "$result") initial
        |> Result.andThen (finish prog)
        |> Result.andThen (\sub -> resolve sub (Generic "$result"))
        |> Result.map (\t -> releaseVariables (freshenAvoid used [ t ] t))

check : Program -> Context -> Expr -> Sort -> Result String Context
check prog locals expr sort =
    expression prog (monomorphic locals) expr sort initial
        |> Result.andThen (finish prog)
        |> Result.andThen (resolveAll locals)

checkGroup : Usage -> Program -> List Elm.FuncDecl -> Result String Context
checkGroup usage prog group =
    let
        prefix =
            if List.length group == 1 then
                always "decl:"

            else
                \name -> "decl:" ++ name ++ ":"

        seed fn =
            let
                placeholder =
                    List.foldr arrow (Generic "$return") (List.map (\x -> Generic ("$param:" ++ x)) fn.params)

                scheme =
                    -- fallback-ok: Unannotated members share provisional monotypes.
                    Dict.get fn.name prog.signatures |> Maybe.withDefault placeholder
            in
            ( fn, freshen (prefix fn.name) scheme )

        members =
            List.map seed group

        current =
            Dict.fromList (List.map (\( fn, t ) -> ( fn.name, t )) members)

        checkOne ( fn, t ) state =
            expression prog Dict.empty (List.foldr ELam fn.body fn.params) t { state | owner = fn.name }
                |> Result.mapError (owned fn.name)

        resolved sub name sort =
            Result.map2 (Dict.insert name) (resolve sub sort |> Result.mapError (owned name))
    in
    List.foldl (\member -> Result.andThen (checkOne member)) (Ok { initial | usage = usage, current = current }) members
        |> Result.andThen (finish prog)
        |> Result.andThen (\sub -> Dict.foldl (resolved sub) (Ok Dict.empty) current)

declarationError : Usage -> Program -> Elm.FuncDecl -> Maybe String
declarationError usage prog fn =
    let
        fail reason =
            Just (fn.name ++ ": " ++ reason)
    in
    case Dict.get fn.name prog.signatures of
        Nothing -> fail "missing signature"

        Just declared ->
            if Set.size (Set.fromList fn.params) /= List.length fn.params then
                fail "duplicate parameters"

            else if not (validate prog declared) then
                fail ("invalid or unsupported annotation " ++ describe declared)

            else
                case checkGroup usage prog [ fn ] of
                    Err reason -> Just reason

                    Ok inferred ->
                        if Dict.get fn.name inferred |> Maybe.map (\t -> generalEnough prog t declared) |> (==) (Just True) then
                            Nothing

                        else
                            fail "signature is more general than its implementation"

{-| Every non-core tag has one constructor scheme, with distinct formal
parameters in the result binding all variables in its fields.
-}
validConstructors : Program -> Bool
validConstructors prog =
    let
        custom =
            Dict.filter (\name _ -> not (Dict.member name Elm.preludeProgram.types)) prog.types

        validCtor owner ctor =
            case Dict.get ctor.name prog.constructors of
                Nothing -> False

                Just scheme ->
                    let
                        family =
                            result scheme

                        params =
                            variables family
                    in
                    String.contains "." ctor.name
                        && not (Dict.member ctor.name prog.funcs)
                        && List.length (arguments scheme)
                        == ctor.arity
                        && validate prog scheme
                        && not (validate Elm.preludeProgram family)
                        && variables scheme
                        == params
                        && (case family of
                                Named name args -> name == owner && List.length args == Set.size params && List.all isParameter args

                                -- fallback-ok: Every constructor must return its own named family.
                                _ -> False
                           )

        isParameter sort =
            case sort of
                Generic _ -> True

                -- fallback-ok: Constructor parameters must be plain type variables.
                _ -> False

        validType ( name, decl ) =
            name == decl.name && String.contains "." name && not (List.isEmpty decl.ctors) && List.all (validCtor name) decl.ctors
    in
    List.all validType (Dict.toList custom)
        && List.sort (List.concatMap (.ctors >> List.map .name) (Dict.values custom))
        == Dict.keys prog.constructors

validate : Program -> Sort -> Bool
validate prog sort =
    charge Dict.empty 512 65536 sort > 0 && validShape prog sort

validShape : Program -> Sort -> Bool
validShape prog sort =
    case sort of
        Generic name -> not (String.isEmpty name)

        Restricted bound name -> bound == sourceBound bound && not (String.isEmpty name)

        Rigid _ _ -> False

        Fields row fields ->
            -- fallback-ok: Closed rows have no row identifier to validate.
            Maybe.withDefault True (Maybe.map (\name -> not (String.isEmpty name || String.startsWith "!" name)) row)
                && Elm.fieldNamesUnique fields
                && List.all (Tuple.second >> validShape prog) fields

        Named name args ->
            let
                arity =
                    if List.member name [ "Bool", "Char", "String", "Unit", "Int", "Order", "Proof.Proof", "Proof.Prop", "Proof.Steps" ] then
                        0

                    else if List.member name [ "List", "Maybe", "Array.Array", "Set.Set" ] then
                        1

                    else if List.member name [ "->", "Result", "Pair", "Dict.Dict" ] then
                        2

                    else if name == "Triple" then
                        3

                    else
                        case Dict.get name prog.types |> Maybe.andThen (\t -> List.head t.ctors) |> Maybe.andThen (\c -> Dict.get c.name prog.constructors) |> Maybe.map result of
                            Just (Named _ params) -> List.length params

                            -- fallback-ok: A missing constructor family cannot match any argument count.
                            _ -> -1
            in
            List.length args == arity && List.all (validShape prog) args

generalEnough : Program -> Sort -> Sort -> Bool
generalEnough prog inferred declared =
    (unify (freshen "inferred:" inferred) (rigid declared) initial |> Result.andThen (finish prog) |> Result.toMaybe) /= Nothing

type Domain
    = Empty
    | NonRecord
    | Row (List String)

{-| The fixed point includes row labels. A nonempty type may still be
an impossible record extension. Recursive edges can only use completed
positive evidence. Revisit blocked cycles if this pass found a witness.
-}
type alias InhabitedMemo =
    { known : Set ( String, List ( String, List String ) ), visited : Set ( String, List ( String, List String ) ), fuel : Int }

inhabited : Program -> Sort -> Bool
inhabited prog sort =
    inhabitedSettle prog sort Set.empty 4096

inhabitedSettle : Program -> Sort -> Set ( String, List ( String, List String ) ) -> Int -> Bool
inhabitedSettle prog sort known fuel =
    if fuel <= 0 then False
    else
        case inhabitedVisit prog Dict.empty sort { known = known, visited = Set.empty, fuel = fuel } of
            ( Empty, pass ) -> pass.fuel > 0 && pass.known /= known && inhabitedSettle prog sort pass.known pass.fuel
            -- fallback-ok: Both ordinary and record domains contain a value.
            _ -> True

inhabitedKeyPart : Domain -> ( String, List String )
inhabitedKeyPart domain =
    case domain of
        Empty -> ( "", [] )
        NonRecord -> ( "N", [] )
        Row labels -> ( "R", labels )

inhabitedExtend : List String -> Domain -> List Domain -> Domain
inhabitedExtend names fields items =
    case ( List.all (\d -> d /= Empty) items, fields ) of
        ( True, Row more ) ->
            case List.foldl (\n m -> Maybe.andThen (\s -> if Set.member n s then Nothing else Just (Set.insert n s)) m) (Just (Set.fromList more)) names of
                Just labels -> Row (Set.toList labels)
                Nothing -> Empty
        -- fallback-ok: Only inhabited records supply a row.
        _ -> Empty

inhabitedZipDistinct : List Sort -> List Domain -> Dict String Domain -> Maybe (Dict String Domain)
inhabitedZipDistinct params values acc =
    case ( params, values ) of
        ( _, [] ) -> Just acc
        ( [], _ ) -> Nothing
        ( p :: ps, v :: vs ) ->
            let k = describe p in
            if Dict.member k acc then Nothing else inhabitedZipDistinct ps vs (Dict.insert k v acc)

inhabitedBuiltin : String -> Bool
inhabitedBuiltin name =
    case name of
        "List" -> True
        "Maybe" -> True
        "Set.Set" -> True
        "Dict.Dict" -> True
        "Array.Array" -> True
        "Int" -> True
        "String" -> True
        "Char" -> True
        "Unit" -> True
        "Bool" -> True
        "Order" -> True
        -- fallback-ok: Only listed built-in type names are always inhabited.
        _ -> False

inhabitedVisit : Program -> Dict String Domain -> Sort -> InhabitedMemo -> ( Domain, InhabitedMemo )
inhabitedVisit prog env t memo =
    if memo.fuel <= 0 then ( Empty, memo )
    else
        let
            nextMemo = { known = memo.known, visited = memo.visited, fuel = memo.fuel - 1 }
            survey bindings items initMemo =
                let
                    ( rev, done ) =
                        List.foldl
                            (\item ( acc, cur ) ->
                                if cur.fuel <= 0 then ( Empty :: acc, cur )
                                else let ( d, afterItem ) = inhabitedVisit prog bindings item cur in ( d :: acc, afterItem )
                            )
                            ( [], initMemo )
                            items
                in
                ( List.reverse rev, done )
        in
        case t of
            -- fallback-ok: Free variables range over inhabited domains.
            Generic x -> ( Dict.get x env |> Maybe.withDefault NonRecord, nextMemo )
            Restricted _ _ -> ( NonRecord, nextMemo )
            Rigid _ _ -> ( Empty, nextMemo )
            Fields row fs ->
                let
                    ( items, after ) = survey env (List.map Tuple.second fs) nextMemo
                    -- fallback-ok: An absent or abstract extension adds no known fields.
                    base = Maybe.andThen (\x -> Dict.get x env) row |> Maybe.withDefault (Row [])
                in
                ( inhabitedExtend (List.map Tuple.first fs) base items, after )
            Named "->" [ _, output ] ->
                let ( d, after ) = inhabitedVisit prog env output nextMemo in
                ( if d == Empty then Empty else NonRecord, after )
            Named name args ->
                if inhabitedBuiltin name then ( NonRecord, nextMemo )
                else
                    let
                        ( values, after ) = survey env args nextMemo
                        key = ( name, List.map inhabitedKeyPart values )
                        -- fallback-ok: An unknown type has no witnesses.
                        ctors = Dict.get name prog.types |> Maybe.map (.ctors >> List.filterMap (\c -> ctorScheme prog c.name)) |> Maybe.withDefault []
                    in
                    if after.fuel <= 0 then ( Empty, after )
                    else if Set.member key after.known then ( NonRecord, after )
                    else if Set.member key after.visited then ( Empty, after )
                    else
                        let
                            checkCtor scheme ( found, cur ) =
                                if found || cur.fuel <= 0 then ( found, cur )
                                else
                                    case result scheme of
                                        Named owner params ->
                                            if owner == name then
                                                case inhabitedZipDistinct params values Dict.empty of
                                                    Just bindings ->
                                                        let ( ds, done ) = survey bindings (arguments scheme) cur in
                                                        ( List.all (\d -> d /= Empty) ds, done )
                                                    Nothing -> ( False, cur )
                                            else ( False, cur )
                                        -- fallback-ok: Only a constructor of the current family can supply a new witness.
                                        _ -> ( False, cur )
                        in
                        case List.foldl checkCtor ( False, { known = after.known, visited = Set.insert key after.visited, fuel = after.fuel } ) ctors of
                            ( True, pass ) -> ( NonRecord, { known = Set.insert key pass.known, visited = pass.visited, fuel = pass.fuel } )
                            ( False, pass ) -> ( Empty, pass )
