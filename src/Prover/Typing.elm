module Prover.Typing exposing
    ( Context
    , allowsEquality
    , arguments
    , arrow
    , atom
    , bool
    , builtins
    , check
    , checkDeclaration
    , compatible
    , constructors
    , ctorScheme
    , describe
    , freshen
    , generalEnough
    , inductionConstructors
    , infer
    , inhabited
    , int
    , isComparable
    , judge
    , result
    , rigid
    , specialize
    , substitute
    , typeName
    , validate
    )

{-| First-order type checking for lowered Elm. Signatures are schemes, local
parameters are monomorphic, and every binding of a metavariable checks for
cycles. The same constraints are used for source checking and LCF rules.
-}

import Dict exposing (Dict)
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
        Named "->" [ a, b ] ->
            a :: arguments b

        _ ->
            []


result : Sort -> Sort
result sort =
    case sort of
        Named "->" [ _, b ] ->
            result b

        _ ->
            sort


typeName : Sort -> String
typeName sort =
    case sort of
        Named name _ ->
            name

        Fields _ _ ->
            "Record"

        _ ->
            ""


describe : Sort -> String
describe sort =
    case sort of
        Named "->" [ a, b ] ->
            "(" ++ describe a ++ " -> " ++ describe b ++ ")"

        Named name [] ->
            name

        Named name args ->
            name ++ "(" ++ String.join ", " (List.map describe args) ++ ")"

        Fields _ fields ->
            "{" ++ String.join ", " (List.map (\( k, t ) -> k ++ " : " ++ describe t) fields) ++ "}"

        Generic name ->
            name

        Restricted req name ->
            Elm.requirementName req ++ " " ++ name

        Rigid _ name ->
            name


constructors : Context
constructors =
    let
        a =
            Generic "a"

        b =
            Generic "b"

        c =
            Generic "c"

        list =
            Named "List" [ a ]

        maybe =
            Named "Maybe" [ a ]

        outcome =
            Named "Result" [ a, b ]
    in
    Dict.fromList
        [ ( "$Dict", arrow (Named "List" [ Named "Pair" [ a, b ] ]) (Named "Dict.Dict" [ a, b ]) )
        , ( "$Set", arrow list (Named "Set.Set" [ a ]) )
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
                Named "Dict.Dict" [ a, b ] ->
                    Named "List" [ Named "Pair" [ a, b ] ]

                Named "Set.Set" [ a ] ->
                    Named "List" [ a ]

                Named "Array.Array" [ a ] ->
                    Named "List" [ a ]

                Named "->" [ a, b ] ->
                    arrow (private a) (private b)

                _ ->
                    t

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
        a =
            Generic "a"

        b =
            Generic "b"

        c =
            Generic "c"

        d =
            Generic "d"

        comparable =
            Restricted Ordered "a"

        element =
            Restricted Equality "a"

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

        set =
            Named "Set.Set" [ comparable ]

        dict =
            Named "Dict.Dict" [ comparable, b ]

        fn args output =
            List.foldr arrow output args

        prop =
            atom "Proof.Prop"

        proof =
            atom "Proof.Proof"

        steps =
            atom "Proof.Steps"
    in
    Dict.fromList
        [ ( "Basics.identity", arrow a a )
        , ( "Basics.always", fn [ a, b ] a )
        , ( "Basics.not", arrow bool bool )
        , ( "Basics.negate", arrow int int )
        , ( "Basics.modBy", fn [ int, int ] int )
        , ( "Basics.compare", fn [ comparable, comparable ] (atom "Order") )
        , ( "Basics.min", fn [ comparable, comparable ] comparable )
        , ( "Basics.max", fn [ comparable, comparable ] comparable )
        , ( "Basics.abs", arrow int int )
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


type alias State =
    { next : Int
    , substitutions : Context
    , constraints : List ( Requirement, Sort )
    , current : Maybe ( String, Sort )
    }


type alias Checked =
    Result String State


initial : State
initial =
    { next = 0, substitutions = Dict.empty, constraints = [], current = Nothing }


mapVariables : (String -> Sort) -> Sort -> Sort
mapVariables f sort =
    case sort of
        Generic x ->
            f x

        Restricted req x ->
            case f x of
                Generic y ->
                    Restricted req y

                Rigid _ y ->
                    Rigid (Just req) y

                concrete ->
                    concrete

        Rigid _ _ ->
            sort

        Named name args ->
            Named name (List.map (mapVariables f) args)

        Fields row fields ->
            let
                rename name =
                    case f name of
                        Generic var ->
                            var

                        Rigid _ var ->
                            "!" ++ var

                        _ ->
                            name
            in
            Fields (Maybe.map rename row) (List.map (\( k, v ) -> ( k, mapVariables f v )) fields)


freshen : String -> Sort -> Sort
freshen prefix =
    mapVariables (\x -> Generic (prefix ++ x))


rigid : Sort -> Sort
rigid =
    mapVariables (Rigid Nothing)


substitute : Context -> Sort -> Sort
substitute env =
    mapVariables (\x -> Dict.get x env |> Maybe.withDefault (Generic x))


resolve : Context -> Sort -> Sort
resolve env sort =
    let
        variable x =
            case Dict.get x env of
                Just (Restricted req y) ->
                    Restricted req y

                Just t ->
                    resolve env t

                Nothing ->
                    sort
    in
    case sort of
        Generic x ->
            variable x

        Restricted _ x ->
            variable x

        Rigid _ _ ->
            sort

        Named name args ->
            Named name (List.map (resolve env) args)

        Fields row fields ->
            let
                current =
                    List.map (\( k, v ) -> ( k, resolve env v )) fields
            in
            case row |> Maybe.andThen (\name -> Dict.get (rowKey name) env) of
                Just extension ->
                    case resolve env extension of
                        Fields tail extra ->
                            Fields tail (List.sortBy Tuple.first (current ++ extra))

                        _ ->
                            Fields row current

                Nothing ->
                    Fields row current


rowKey : String -> String
rowKey name =
    "row:" ++ name


rowVar : State -> String
rowVar state =
    "?" ++ String.fromInt state.next


occurs : String -> Sort -> Bool
occurs x sort =
    case sort of
        Generic name ->
            name == x

        Restricted _ name ->
            name == x

        Rigid _ _ ->
            False

        Named _ args ->
            List.any (occurs x) args

        Fields row fields ->
            Just x == Maybe.map rowKey row || List.any (Tuple.second >> occurs x) fields


eraseRequirements : Sort -> Sort
eraseRequirements t =
    case t of
        Restricted _ name ->
            Generic name

        Named tag args ->
            Named tag (List.map eraseRequirements args)

        Fields row fields ->
            Fields row (List.map (\( k, field ) -> ( k, eraseRequirements field )) fields)

        _ ->
            t


constrain : Requirement -> Sort -> State -> State
constrain req t state =
    { state | constraints = ( req, t ) :: state.constraints }


requirements : Sort -> State -> State
requirements sort state =
    case sort of
        Restricted req name ->
            constrain req (Generic name) state

        Named _ args ->
            List.foldl requirements state args

        Fields _ fields ->
            List.foldl (Tuple.second >> requirements) state fields

        _ ->
            state


unify : Sort -> Sort -> State -> Checked
unify left right input =
    let
        state =
            requirements left (requirements right input)

        operand t =
            case resolve state.substitutions t of
                Restricted _ x ->
                    Generic x

                resolved ->
                    resolved

        a =
            operand left

        b =
            operand right

        mismatch () =
            Err ("Type mismatch, expected " ++ describe a ++ " but found " ++ describe b)

        bind name t =
            if occurs name t then
                Err "Infinite type in expression"

            else
                Ok { state | substitutions = Dict.insert name (eraseRequirements t) state.substitutions }

        rows leftRow xs rightRow ys =
            let
                first =
                    Dict.fromList xs

                second =
                    Dict.fromList ys

                onlyLeft =
                    List.filter (\( k, _ ) -> not (Dict.member k second)) xs

                onlyRight =
                    List.filter (\( k, _ ) -> not (Dict.member k first)) ys

                extend name tail extra st =
                    let
                        extension =
                            resolve st.substitutions (Fields tail extra)
                    in
                    if String.startsWith "!" name || occurs (rowKey name) extension then
                        Err "Incompatible or infinite record row"

                    else
                        Ok { st | substitutions = Dict.insert (rowKey name) extension st.substitutions }

                tails st =
                    case ( leftRow, rightRow ) of
                        ( Nothing, Nothing ) ->
                            if List.isEmpty onlyLeft && List.isEmpty onlyRight then
                                Ok st

                            else
                                mismatch ()

                        ( Just l, Nothing ) ->
                            if List.isEmpty onlyLeft then
                                extend l Nothing onlyRight st

                            else
                                mismatch ()

                        ( Nothing, Just r ) ->
                            if List.isEmpty onlyRight then
                                extend r Nothing onlyLeft st

                            else
                                mismatch ()

                        ( Just l, Just r ) ->
                            if l == r then
                                if List.isEmpty onlyLeft && List.isEmpty onlyRight then
                                    Ok st

                                else
                                    mismatch ()

                            else if List.isEmpty onlyLeft && not (String.startsWith "!" l) then
                                extend l (Just r) onlyRight st

                            else if List.isEmpty onlyRight then
                                extend r (Just l) onlyLeft st

                            else
                                extend l (Just (rowVar st)) onlyRight (next st)
                                    |> Result.andThen (extend r (Just (rowVar st)) onlyLeft)

                common key value acc =
                    case Dict.get key second of
                        Just other ->
                            acc |> Result.andThen (unify value other)

                        Nothing ->
                            acc
            in
            if not (Elm.fieldNamesUnique xs && Elm.fieldNamesUnique ys) then
                Err "Duplicate record field"

            else
                Dict.foldl common (tails state) first
    in
    if a == b then
        Ok state

    else
        case ( a, b ) of
            ( Generic x, t ) ->
                bind x t

            ( t, Generic x ) ->
                bind x t

            ( Named x xs, Named y ys ) ->
                if x == y && List.length xs == List.length ys then
                    List.foldl (\( u, v ) res -> res |> Result.andThen (unify u v)) (Ok state) (List.map2 Tuple.pair xs ys)

                else
                    mismatch ()

            ( Fields oa xs, Fields ob ys ) ->
                rows oa xs ob ys

            _ ->
                mismatch ()


compatible : Sort -> Sort -> Bool
compatible a b =
    case unify (freshen "a:" a) (freshen "b:" b) initial of
        Ok _ ->
            True

        Err _ ->
            False


fresh : State -> Sort
fresh state =
    Generic ("?" ++ String.fromInt state.next)


next : State -> State
next state =
    { state | next = state.next + 1 }


instantiate : State -> Sort -> Sort
instantiate state =
    freshen ("?" ++ String.fromInt state.next ++ ":")


lookup : Context -> Context -> String -> Sort -> State -> Checked
lookup table builtin name expected state =
    case Dict.get name table of
        Just t ->
            unify expected (instantiate state t) (next state)

        Nothing ->
            case Dict.get name builtin of
                Just t ->
                    unify expected (instantiate state t) (next state)

                Nothing ->
                    Err ("Unresolved identifier " ++ name)


ctorScheme : Program -> String -> Maybe Sort
ctorScheme prog name =
    case Dict.get name prog.constructors of
        Just t ->
            Just t

        Nothing ->
            Dict.get name constructors


{-| Induction uses the same complete constructor family and schemes as
term typing. Reject missing, duplicated or mislabelled cases even for a
program built directly via the Elm API.
-}
inductionConstructors : Program -> String -> Maybe (List Elm.CtorDecl)
inductionConstructors prog name =
    let
        collect tag scheme acc =
            if typeName (result scheme) == name then
                Dict.insert tag (List.length (arguments scheme)) acc

            else
                acc

        actual =
            Dict.foldl collect (Dict.foldl collect Dict.empty constructors) prog.constructors
    in
    case Dict.get name prog.types of
        Just decl ->
            if decl.name == name && not (Dict.isEmpty actual) && Dict.size actual == List.length decl.ctors && Dict.fromList (List.map (\c -> ( c.name, c.arity )) decl.ctors) == actual then
                Just decl.ctors

            else
                Nothing

        Nothing ->
            Nothing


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
        PWild ->
            Ok ( vars, state )

        PVar name ->
            bind name vars state

        PBool _ ->
            literal bool

        PInt n ->
            if Elm.isSafeInt n then
                literal int

            else
                Err "Integer pattern outside the exact range"

        PString _ ->
            literal (atom "String")

        PChar _ ->
            literal (atom "Char")

        PUnit ->
            literal (atom "Unit")

        PAs inner x ->
            patternContext prog inner expected vars state |> Result.andThen (\( more, st ) -> bind x more st)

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
                            (\( p, t ) acc ->
                                acc |> Result.andThen (\( env, st ) -> patternContext prog p t env st)
                            )
                            (unify expected (result sort) (next state) |> Result.map (Tuple.pair vars))
                            (List.map2 Tuple.pair ps fields)


{-| Decide coverage on the typed pattern matrix. Selecting a constructor
specializes every row, including default rows, and retains all other
columns. This handles nested constructors and ordered overlaps. Infinite
literal domains always need a default.
-}
withoutAlias : Pattern -> Pattern
withoutAlias pattern =
    case pattern of
        PAs inner _ ->
            withoutAlias inner

        _ ->
            pattern


irrefutable : Pattern -> Bool
irrefutable pattern =
    case withoutAlias pattern of
        PWild ->
            True

        PVar _ ->
            True

        PUnit ->
            True

        PRecord _ ->
            True

        _ ->
            False


covered : Program -> List (List Pattern) -> Bool
covered prog rows =
    let
        default row =
            case row of
                p :: rest ->
                    if irrefutable p then
                        Just rest

                    else
                        Nothing

                [] ->
                    Nothing

        first row =
            case row of
                p :: _ ->
                    if irrefutable p then
                        Nothing

                    else
                        Just (withoutAlias p)

                [] ->
                    Nothing

        specializeRow ctor row =
            case row of
                p :: rest ->
                    case withoutAlias p of
                        PCtor tag args ->
                            if tag == ctor.name then
                                Just (args ++ rest)

                            else
                                Nothing

                        PBool b ->
                            if
                                (if b then
                                    "True"

                                 else
                                    "False"
                                )
                                    == ctor.name
                            then
                                Just rest

                            else
                                Nothing

                        _ ->
                            if irrefutable p then
                                Just (List.repeat ctor.arity PWild ++ rest)

                            else
                                Nothing

                [] ->
                    Nothing

        complete name =
            case Dict.get name prog.types of
                Just decl ->
                    List.all (\ctor -> covered prog (List.filterMap (specializeRow ctor) rows)) decl.ctors

                Nothing ->
                    False
    in
    if List.isEmpty rows then
        False

    else if List.any (List.all irrefutable) rows || covered prog (List.filterMap default rows) then
        True

    else
        case List.filterMap first rows |> List.head of
            Just (PBool _) ->
                complete "Bool"

            Just (PCtor tag _) ->
                case ctorScheme prog tag of
                    Just scheme ->
                        if List.member tag [ "$Set", "$Dict", "$Array" ] then
                            covered prog (List.filterMap (specializeRow { name = tag, arity = 1 }) rows)

                        else
                            complete (typeName (result scheme))

                    Nothing ->
                        False

            _ ->
                False


type alias Scheme =
    { sort : Sort, quantified : Set String }


type alias Scope =
    Dict String Scheme


fixedScheme : Sort -> Scheme
fixedScheme t =
    Scheme t Set.empty


monomorphic : Context -> Scope
monomorphic =
    Dict.map (\_ -> fixedScheme)


variables : Sort -> Set String
variables t =
    case t of
        Generic name ->
            Set.singleton name

        Restricted _ name ->
            Set.singleton name

        Rigid _ _ ->
            Set.empty

        Named _ args ->
            List.foldl (variables >> Set.union) Set.empty args

        Fields row fields ->
            List.foldl (Tuple.second >> variables >> Set.union) (Maybe.map Set.singleton row |> Maybe.withDefault Set.empty) fields


{-| Only a let definition generalizes. Variables shared with an enclosing
binding or with the monomorphic recursive declaration remain fixed.
-}
generalize : Program -> Scope -> Sort -> State -> Result String Scheme
generalize prog locals sort state =
    let
        close sub =
            let
                free _ scheme acc =
                    Set.union acc (Set.diff (variables (resolve sub scheme.sort)) scheme.quantified)

                recursive =
                    state.current |> Maybe.map (Tuple.second >> resolve sub >> variables) |> Maybe.withDefault Set.empty

                resolved =
                    resolve sub sort
            in
            Scheme resolved (Set.diff (variables resolved) (Dict.foldl free recursive locals))
    in
    finish prog state |> Result.map close


expression : Program -> Scope -> Expr -> Sort -> State -> Checked
expression prog locals expr expected state =
    let
        go =
            expression prog locals

        shadows x =
            state.current /= Nothing && not (String.startsWith "$" x) && Dict.member x locals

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
                fields =
                    List.indexedMap (\i ( k, _ ) -> ( k, Generic ("?" ++ String.fromInt (state.next + i)) )) fs
            in
            if not (Elm.fieldNamesUnique fs) then
                Err "Duplicate record field"

            else
                unify expected (Fields row (List.sortBy Tuple.first fields)) { state | next = state.next + List.length fields + 1 }
                    |> checkArgs (List.map Tuple.second fs) (List.map Tuple.second fields)
    in
    case expr of
        EInt n ->
            if Elm.isSafeInt n then
                literal int

            else
                Err "Integer outside the exact range"

        EBool _ ->
            literal bool

        EUnit ->
            literal (atom "Unit")

        EChar _ ->
            literal (atom "Char")

        EString _ ->
            literal (atom "String")

        EGlobal name ->
            case state.current of
                Just ( owner, self ) ->
                    if name == owner then
                        literal self

                    else
                        lookup prog.signatures builtins name expected state

                Nothing ->
                    lookup prog.signatures builtins name expected state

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

                Nothing ->
                    Err ("Unbound variable " ++ x)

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
                Nothing ->
                    Err ("Unknown constructor " ++ name)

                Just scheme ->
                    let
                        sort =
                            instantiate state scheme
                    in
                    unify expected (result sort) st
                        |> checkArgs args (arguments sort)

        ERecord fields ->
            record Nothing fields

        EAccess base field ->
            go base (Fields (Just (rowVar state)) [ ( field, expected ) ]) st

        EUpdate base fields ->
            record (Just (rowVar state)) fields |> Result.andThen (go base expected)

        ELam x body ->
            if shadows x then
                Err ("Duplicate or shadowing lambda parameter " ++ x)

            else if Elm.variable x then
                unify expected (arrow one two) (next st)
                    |> Result.andThen (expression prog (Dict.insert x (fixedScheme one) locals) body two)

            else
                Err ("Invalid lambda binder " ++ x)

        EApp f arg ->
            go f (arrow one expected) st |> Result.andThen (go arg one)

        ELet x signature rhs body ->
            let
                ascribe checked =
                    case signature of
                        Nothing ->
                            Ok checked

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
                                Nothing ->
                                    True

                                Just declared ->
                                    generalEnough prog (mapVariables protect scheme.sort) declared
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
                    |> Result.andThen (\checked -> generalize prog locals one checked |> Result.andThen (define checked))

            else
                Err ("Invalid let binder " ++ x)

        EIf c t f ->
            go c bool state |> Result.andThen (go t expected) |> Result.andThen (go f expected)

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
                    |> Result.andThen
                        (\checked ->
                            if covered prog (List.map (\( pat, _ ) -> [ pat ]) arms) then
                                Ok checked

                            else
                                Err "Non-exhaustive case expression or destructuring pattern"
                        )

        EPrim op args ->
            let
                prim input output arity start =
                    checkArgs args (List.repeat arity input) (unify expected output start)
            in
            case op of
                PNot ->
                    prim bool bool 1 state

                PAnd ->
                    prim bool bool 2 state

                POr ->
                    prim bool bool 2 state

                PNeg ->
                    prim int int 1 state

                PStrLen ->
                    prim (atom "String") int 1 state

                PAppend ->
                    prim one one 2 (constrain Appendable one st)

                PEq ->
                    prim one bool 2 (constrain Equality one st)

                PNeq ->
                    prim one bool 2 (constrain Equality one st)

                _ ->
                    if List.member op [ PLt, PLe, PGt, PGe ] then
                        prim one bool 2 (constrain Ordered one st)

                    else
                        prim int int 2 state


isComparable : Sort -> Bool
isComparable t =
    case t of
        Generic _ ->
            True

        Restricted _ _ ->
            True

        Rigid bound _ ->
            List.member bound [ Just Ordered, Just OrderedAppend ]

        Named name [] ->
            List.member name [ "Int", "Char", "String" ]

        Named name args ->
            List.member name [ "List", "Pair", "Triple" ] && List.all isComparable args

        Fields _ _ ->
            False


allowsEquality : Program -> Sort -> Bool
allowsEquality prog sort =
    let
        go seen t =
            case t of
                Generic _ ->
                    True

                Restricted _ _ ->
                    True

                Rigid bound _ ->
                    List.member bound [ Just Ordered, Just Equality, Just OrderedAppend, Just EqualityAppend ]

                Named "->" _ ->
                    False

                Fields row fs ->
                    row == Nothing && List.all (Tuple.second >> go seen) fs

                Named name args ->
                    List.all (go seen) args
                        && (Set.member name seen
                                || (case Dict.get name prog.types of
                                        Nothing ->
                                            True

                                        Just decl ->
                                            List.all
                                                (\ctor ->
                                                    case ctorScheme prog ctor.name of
                                                        Nothing ->
                                                            True

                                                        Just scheme ->
                                                            List.all (go (Set.insert name seen)) (arguments scheme)
                                                )
                                                decl.ctors
                                   )
                           )
    in
    go Set.empty sort


combine : Requirement -> Requirement -> Requirement
combine a b =
    let
        has options =
            List.member a options || List.member b options
    in
    if has [ Appendable, OrderedAppend, EqualityAppend ] then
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


finish : Program -> State -> Result String Context
finish prog state =
    let
        remember name req env =
            case Dict.get name env of
                Just (Restricted existing _) ->
                    Dict.insert name (Restricted (combine req existing) name) env

                _ ->
                    Dict.insert name (Restricted req name) env

        propagate req t env =
            case t of
                Generic name ->
                    remember name req env

                Restricted existing name ->
                    remember name (combine existing req) env

                Named _ args ->
                    List.foldl (propagate req) env args

                Fields _ fields ->
                    List.foldl (Tuple.second >> propagate req) env fields

                Rigid _ _ ->
                    env

        appendable t =
            case t of
                Rigid bound _ ->
                    List.member bound [ Just Appendable, Just OrderedAppend, Just EqualityAppend ]

                _ ->
                    List.member (typeName t) [ "String", "List" ]

        apply req t env =
            case t of
                Generic name ->
                    Ok (remember name req env)

                Restricted existing name ->
                    Ok (remember name (combine existing req) env)

                _ ->
                    if List.member req [ Appendable, OrderedAppend, EqualityAppend ] && not (appendable t) then
                        Err "Only strings and lists can be appended"

                    else if List.member req [ Ordered, OrderedAppend ] then
                        if isComparable t then
                            Ok (propagate Ordered t env)

                        else
                            Err "Invalid ordering on a non-comparable type"

                    else if List.member req [ Equality, EqualityAppend ] then
                        if allowsEquality prog t then
                            Ok (propagate Equality t env)

                        else
                            Err "Elm equality is undefined for functions or unconstrained values"

                    else
                        Ok env

        checkOne ( req, t ) acc =
            acc |> Result.andThen (apply req (resolve state.substitutions t))
    in
    List.foldl checkOne (Ok state.substitutions) state.constraints


{-| Reconcile independently inferred premise contexts and a set of
same-scope term constraints. An open judgment records every variable
dependency, including those no longer printed in its conclusion.
-}
judge : Program -> List Context -> List ( Expr, Sort ) -> Result String Context
judge prog contexts terms =
    solve prog contexts terms |> Result.map Tuple.first


solve : Program -> List Context -> List ( Expr, Sort ) -> Result String ( Context, Context )
solve prog contexts terms =
    let
        names =
            List.foldl (\( expr, _ ) acc -> Set.union (Elm.freeVars expr) acc)
                (Set.fromList (List.concatMap Dict.keys contexts))
                terms
                |> Set.filter Elm.variable

        scope =
            Set.foldl (\x -> Dict.insert x (Generic ("@" ++ x))) Dict.empty names

        merge ctx res =
            res
                |> Result.andThen
                    (\st ->
                        Dict.foldl (\x t acc -> acc |> Result.andThen (unify (Generic ("@" ++ x)) (instantiate st t))) (Ok (next st)) ctx
                    )
    in
    List.foldl
        (\( term, sort ) acc -> acc |> Result.andThen (expression prog (monomorphic scope) term sort))
        (List.foldl merge (Ok initial) contexts)
        terms
        |> Result.andThen (finish prog)
        |> Result.map (\sub -> ( Dict.map (\_ t -> resolve sub t) scope, sub ))


{-| Rigid variables enforce the declared scope during inference. They
are never serialized or exposed in a binder.
-}
releaseVariables : Sort -> Sort
releaseVariables t =
    case t of
        Rigid Nothing x ->
            Generic x

        Rigid (Just req) x ->
            Restricted req x

        Named tag args ->
            Named tag (List.map releaseVariables args)

        Fields row fields ->
            Fields
                (Maybe.map
                    (\x ->
                        if String.startsWith "!" x then
                            String.dropLeft 1 x

                        else
                            x
                    )
                    row
                )
                (List.map (\( k, v ) -> ( k, releaseVariables v )) fields)

        _ ->
            t


{-| A type substitution applies to the whole remaining statement, not
only the first term quantifier. A hypothesis may contain fixed type
variables and cannot be treated as a polymorphic lemma.
-}
specialize : Bool -> Program -> Context -> Sort -> Expr -> Result String ( Context, Sort -> Sort )
specialize polymorphic prog context sort term =
    if not polymorphic then
        judge prog [ context ] [ ( term, rigid sort ) ] |> Result.map (\ctx -> ( ctx, identity ))

    else
        let
            apply ( ctx, sub ) =
                let
                    replace name =
                        case resolve sub (Generic ("inst:" ++ name)) of
                            Generic _ ->
                                Generic name

                            Restricted req _ ->
                                Restricted req name

                            t ->
                                releaseVariables t
                in
                ( ctx, mapVariables replace )
        in
        solve prog [ context ] [ ( term, freshen "inst:" sort ) ] |> Result.map apply


infer : Program -> Context -> Expr -> Result String Sort
infer prog vars expr =
    expression prog (monomorphic (Dict.map (\_ t -> rigid t) vars)) expr (Generic "$result") initial
        |> Result.andThen (finish prog)
        |> Result.map (\sub -> releaseVariables (resolve sub (Generic "$result")))


check : Program -> Context -> Expr -> Sort -> Result String Context
check prog locals expr sort =
    expression prog (monomorphic locals) expr sort initial
        |> Result.andThen (finish prog)
        |> Result.map (\sub -> Dict.map (\_ t -> resolve sub t) locals)


checkDeclaration : Program -> Elm.FuncDecl -> Result String Sort
checkDeclaration prog fn =
    let
        term =
            List.foldr ELam fn.body fn.params

        expected =
            Dict.get fn.name prog.signatures |> Maybe.map (freshen "decl:") |> Maybe.withDefault (Generic "$result")
    in
    expression prog Dict.empty term expected { initial | current = Just ( fn.name, expected ) }
        |> Result.andThen (finish prog)
        |> Result.map (\sub -> resolve sub expected)
        |> Result.mapError (\err -> fn.name ++ ": " ++ err)


validate : Program -> Sort -> Bool
validate prog sort =
    case sort of
        Generic name ->
            not (String.isEmpty name)

        Restricted _ name ->
            not (String.isEmpty name)

        Rigid _ _ ->
            False

        Fields row fields ->
            Maybe.withDefault True (Maybe.map (\name -> not (String.isEmpty name || String.startsWith "!" name)) row)
                && Elm.fieldNamesUnique fields
                && List.all (Tuple.second >> validate prog) fields

        Named name args ->
            let
                arity =
                    case name of
                        "->" ->
                            2

                        "List" ->
                            1

                        "Maybe" ->
                            1

                        "Result" ->
                            2

                        "Pair" ->
                            2

                        "Triple" ->
                            3

                        "Array.Array" ->
                            1

                        "Set.Set" ->
                            1

                        "Dict.Dict" ->
                            2

                        _ ->
                            if List.member name [ "Bool", "Char", "String", "Unit", "Int", "Order", "Proof.Proof", "Proof.Prop", "Proof.Steps" ] then
                                0

                            else
                                case Dict.get name prog.types |> Maybe.andThen (\t -> List.head t.ctors) |> Maybe.andThen (\c -> Dict.get c.name prog.constructors) of
                                    Just scheme ->
                                        case result scheme of
                                            Named _ params ->
                                                List.length params

                                            _ ->
                                                -1

                                    Nothing ->
                                        -1
            in
            List.length args == arity && List.all (validate prog) args


generalEnough : Program -> Sort -> Sort -> Bool
generalEnough prog inferred declared =
    case unify (freshen "inferred:" inferred) (rigid declared) initial |> Result.andThen (finish prog) of
        Ok _ ->
            True

        Err _ ->
            False


{-| Finite constructor trees provide witnesses. A cycle by itself does
not inhabit a type. A function can be inhabited by a constant function.
-}
inhabited : Program -> Sort -> Bool
inhabited prog sort =
    let
        go seen t =
            case t of
                Generic _ ->
                    True

                Restricted _ _ ->
                    True

                Rigid _ _ ->
                    False

                Fields _ fs ->
                    List.all (Tuple.second >> go seen) fs

                Named "->" [ _, output ] ->
                    go seen output

                Named name args ->
                    if List.member name [ "List", "Maybe", "Set.Set", "Dict.Dict", "Array.Array", "Int", "String", "Char", "Unit", "Bool", "Order" ] then
                        True

                    else if Set.member name seen then
                        False

                    else
                        case Dict.get name prog.types of
                            Nothing ->
                                False

                            Just decl ->
                                List.any
                                    (\ctor ->
                                        case ctorScheme prog ctor.name of
                                            Nothing ->
                                                False

                                            Just scheme ->
                                                case result scheme of
                                                    Named _ params ->
                                                        let
                                                            mapping =
                                                                List.map2
                                                                    (\param value ->
                                                                        case param of
                                                                            Generic x ->
                                                                                ( x, value )

                                                                            _ ->
                                                                                ( "", value )
                                                                    )
                                                                    params
                                                                    args
                                                                    |> Dict.fromList
                                                        in
                                                        List.all (substitute mapping >> go (Set.insert name seen)) (arguments scheme)

                                                    _ ->
                                                        False
                                    )
                                    decl.ctors
    in
    go Set.empty sort
