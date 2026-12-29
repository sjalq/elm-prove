module Prover.Elm exposing
    ( ArithmeticCache, Binder, CtorDecl, Expr(..), FuncDecl, Pattern(..), PrimOp(..), Program, Reduction, Requirement(..), Sort(..), TypeDecl
    , addFunc, addType, buildArithmeticCache, children, dependenciesTotal, dependencyOrder, emptyProgram, equivalent, exprToString
    , fieldNamesUnique, freeVars, freshName, globals, hasMutualCycle, headsDistinct, initializationErrors, isSafeInt, isStructurallyTerminating
    , isTotalExpr, isValue, listFrom, listSpine, localMarker, magnitudeBound, matchPattern, patternVars, preludeFor, preludeProgram, primName
    , rawReduction, recursionDescends, requirementName, safeArithmetic, safeArithmeticCached, safeArithmeticWithCache, safeMax, safeMin
    , sortKey, stepRaw, stepTotal, structuralKey, subst, substMany, totalReduction, unrollApp, validFuel, validScalar, validString, validWitness
    , variable, withinTermBudget
    )

{-| Core Elm expression AST, capture-avoiding substitution, target-specific
call-by-value small-step operational semantics, and structural totality
checking.

This module depends only on `elm/core` so it can be audited directly by humans
and lowered into itself during `elm-prove self-check`.

-}

import Dict exposing (Dict)
import Prover.Graph as Graph
import Prover.Int64 as I
import Prover.Numeric as Num
import Set exposing (Set)

type alias CtorDecl =
    { name : String, arity : Int }

type alias TypeDecl =
    { name : String, ctors : List CtorDecl }

type alias FuncDecl =
    { name : String, params : List String, body : Expr, isTotal : Bool }

{-| Types in the first-order core. Type variables in a global signature are
instantiated freshly at every use. A binder always carries its own sort.
-}
type Sort
    = Named String (List Sort)
    | Generic String
    | Restricted Requirement String
    | Rigid (Maybe Requirement) String
    | Fields (Maybe String) (List ( String, Sort ))

{-| Primitive operations restrict how a polymorphic value may be
instantiated. These constraints travel with inferred type schemes.
-}
type Requirement
    = Numeric | Ordered | Equality | Appendable | OrderedAppend | EqualityAppend | Lawful Requirement

requirementName : Requirement -> String
requirementName requirement =
    case requirement of
        Numeric -> "number"
        Ordered -> "comparable"
        Equality -> "equatable"
        Appendable -> "appendable"
        OrderedAppend -> "compappend"
        EqualityAppend -> "eqappend"
        Lawful bound -> "lawful " ++ requirementName bound

type alias Binder =
    { name : String, sort : Sort }

type alias Program =
    { target : Num.Target, types : Dict String TypeDecl, funcs : Dict String FuncDecl, signatures : Dict String Sort, constructors : Dict String Sort }

type PrimOp
    = PAdd | PSub | PMul | PIntDiv | PModBy | PNeg | PEq | PNeq | PLt | PLe | PGt | PGe | PAnd | POr | PNot | PAppend | PStrLen

type Pattern
    = PWild | PVar String | PInt Int | PBool Bool | PString String | PChar Char | PUnit | PCtor String (List Pattern) | PAs Pattern String | PRecord (List ( String, String ))

type Expr
    = EVar String | EGlobal String | EInt Int | EWide I.Int64 | EBool Bool | EString String | EChar Char | EUnit
    | ECtor String (List Expr) | ERecord (List ( String, Expr )) | EAccess Expr String | EUpdate Expr (List ( String, Expr ))
    | ELam String Expr | EApp Expr Expr | ELet String (Maybe Sort) Expr Expr | EIf Expr Expr Expr
    | ECase Expr (List ( Pattern, Expr )) | EPrim PrimOp (List Expr)

safeMax : Int
safeMax = I.safeMax

safeMin : Int
safeMin = -9007199254740991

intervalMin : Int
intervalMin = -4194303

isSafeInt : Int -> Bool
isSafeInt = I.safe

{-| Fuel is supplied by untrusted certificates. The per-chain bound limits
both the number of intermediate terms and the expanded LCF trace.
-}
validFuel : Int -> Bool
validFuel n = n >= 0 && n <= 65536

validScalar : Char -> Bool
validScalar ch =
    let code = Char.toCode ch in code >= 0 && code <= 0x0010FFFF && (code < 0xD800 || code > 0xDFFF) && Char.fromCode code == ch

validString : String -> Bool
validString = String.all validScalar

variable : String -> Bool
variable name = not (String.isEmpty name || String.contains "." name)

fieldNamesUnique : List ( String, a ) -> Bool
fieldNamesUnique fields =
    let
        go seen rest =
            case rest of
                [] -> True
                ( name, _ ) :: tail -> if Set.member name seen then False else go (Set.insert name seen) tail
    in
    go Set.empty fields

listSpine : Expr -> ( List Expr, Expr )
listSpine expr =
    let
        collect rev current =
            case current of
                ECtor "::" [ h, t ] -> collect (h :: rev) t

                -- fallback-ok: Stop at the untouched tail of a list spine.
                _ -> ( List.reverse rev, current )
    in
    collect [] expr

listFrom : List Expr -> Expr -> Expr
listFrom items tail = List.foldr (\h t -> ECtor "::" [ h, t ]) tail items

emptyProgram : Program
emptyProgram = { target = Num.Exact, types = Dict.empty, funcs = Dict.empty, signatures = Dict.empty, constructors = Dict.empty }

addType : TypeDecl -> Program -> Program
addType decl prog = { prog | types = Dict.insert decl.name decl prog.types }

addFunc : FuncDecl -> Program -> Program
addFunc decl prog = { prog | funcs = Dict.insert decl.name decl prog.funcs }

{-| A collection has a nominal public type even during reduction. Only
its private implementation uses a list. Keeping this boundary in the AST
lets the kernel type-check every individual transition, including nested
reductions such as a dictionary passed to another function.
-}
addCollection : String -> List String -> Bool -> FuncDecl -> Program -> Program
addCollection tag inputs packed fn prog =
    let
        internal = "$" ++ fn.name
        collections = Set.fromList inputs
        argument name =
            if Set.member name collections then EVar ("$items_" ++ name)
            else EVar name
        call = List.foldl (\name f -> EApp f (argument name)) (EGlobal internal) fn.params
        unpack name body = ECase (EVar name) [ ( PCtor tag [ PVar ("$items_" ++ name) ], body ) ]
        implementation =
            if packed then ECtor tag [ call ]
            else call
    in
    prog
        |> addFunc { fn | name = internal }
        |> addFunc { fn | body = List.foldr unpack implementation inputs }

{-| Standard Elm prelude types and pure algebraic models of core functions.
-}
preludeProgram : Program
preludeProgram = preludeFor Num.Exact

preludeFor : Num.Target -> Program
preludeFor target =
    let
        family name constructors = addType (TypeDecl name (List.map (\( tag, arity ) -> CtorDecl tag arity) constructors))
        total name params body = addFunc { name = name, params = params, body = body, isTotal = True }
        coll tag inputs packed name params body = addCollection tag inputs packed { name = name, params = params, body = body, isTotal = True }
    in
    { emptyProgram | target = target }
        |> family "Bool" [ ( "True", 0 ), ( "False", 0 ) ]
        |> family "Unit" [ ( "()", 0 ) ]
        |> family "Nat" [ ( "Zero", 0 ), ( "Succ", 1 ) ]
        |> family "List" [ ( "[]", 0 ), ( "::", 2 ) ]
        |> family "Maybe" [ ( "Nothing", 0 ), ( "Just", 1 ) ]
        |> family "Result" [ ( "Err", 1 ), ( "Ok", 1 ) ]
        |> family "Order" [ ( "LT", 0 ), ( "EQ", 0 ), ( "GT", 0 ) ]
        |> family "Pair" [ ( "Pair", 2 ) ]
        |> family "Triple" [ ( "Triple", 3 ) ]
        |> addFunc { name = "Basics.modBy" , params = [ "modulus", "value" ] , body = EPrim PModBy [ EVar "modulus", EVar "value" ] , isTotal = Num.totalModulus target}
        |> total "Basics.negate" [ "value" ] (EPrim PNeg [ EVar "value" ])
        |> total "Basics.abs" [ "n" ] (EIf (EPrim PLt [ EVar "n", EInt 0 ]) (EPrim PNeg [ EVar "n" ]) (EVar "n"))
        |> total "Basics.min" [ "x", "y" ] (EIf (EPrim PLt [ EVar "x", EVar "y" ]) (EVar "x") (EVar "y"))
        |> total "Basics.max" [ "x", "y" ] (EIf (EPrim PGt [ EVar "x", EVar "y" ]) (EVar "x") (EVar "y"))
        |> total "Result.withDefault" [ "d", "r" ] (ECase (EVar "r") [ ( PCtor "Ok" [ PVar "v" ], EVar "v" ), ( PCtor "Err" [ PWild ], EVar "d" ) ])
        |> total "Result.map" [ "f", "r" ] (ECase (EVar "r") [ ( PCtor "Ok" [ PVar "v" ], ECtor "Ok" [ EApp (EVar "f") (EVar "v") ] ), ( PCtor "Err" [ PVar "e" ], ECtor "Err" [ EVar "e" ] ) ])
        |> total "Result.mapError" [ "f", "r" ] (ECase (EVar "r") [ ( PCtor "Ok" [ PVar "v" ], ECtor "Ok" [ EVar "v" ] ), ( PCtor "Err" [ PVar "e" ], ECtor "Err" [ EApp (EVar "f") (EVar "e") ] ) ])
        |> total "Result.map2" [ "f", "ra", "rb" ] (ECase (EVar "ra") [ ( PCtor "Err" [ PVar "e" ], ECtor "Err" [ EVar "e" ] ), ( PCtor "Ok" [ PVar "a" ], ECase (EVar "rb") [ ( PCtor "Err" [ PVar "e" ], ECtor "Err" [ EVar "e" ] ), ( PCtor "Ok" [ PVar "b" ], ECtor "Ok" [ EApp (EApp (EVar "f") (EVar "a")) (EVar "b") ] ) ] ) ])
        |> total "Result.andThen" [ "f", "r" ] (ECase (EVar "r") [ ( PCtor "Ok" [ PVar "v" ], EApp (EVar "f") (EVar "v") ), ( PCtor "Err" [ PVar "e" ], ECtor "Err" [ EVar "e" ] ) ])
        |> total "Result.toMaybe" [ "r" ] (ECase (EVar "r") [ ( PCtor "Ok" [ PVar "v" ], ECtor "Just" [ EVar "v" ] ), ( PCtor "Err" [ PWild ], ECtor "Nothing" [] ) ])
        |> total "List.concat" [ "xs" ] (EApp (EApp (EApp (EGlobal "List.foldr") (EGlobal "List.append")) (ECtor "[]" [])) (EVar "xs"))
        |> total "String.length" [ "s" ] (EPrim PStrLen [ EVar "s" ])
        |> total "Basics.not" [ "b" ] (EPrim PNot [ EVar "b" ])
        |> total "Basics.identity" [ "x" ] (EVar "x")
        |> total "Basics.always" [ "x", "_" ] (EVar "x")
        |> total "Tuple.pair" [ "a", "b" ] (ECtor "Pair" [ EVar "a", EVar "b" ])
        |> total "Tuple.first" [ "p" ] (ECase (EVar "p") [ ( PCtor "Pair" [ PVar "a", PWild ], EVar "a" ) ])
        |> total "Tuple.second" [ "p" ] (ECase (EVar "p") [ ( PCtor "Pair" [ PWild, PVar "b" ], EVar "b" ) ])
        |> total "Tuple.mapFirst" [ "f", "p" ] (ECase (EVar "p") [ ( PCtor "Pair" [ PVar "a", PVar "b" ], ECtor "Pair" [ EApp (EVar "f") (EVar "a"), EVar "b" ] ) ])
        |> total "Tuple.mapSecond" [ "f", "p" ] (ECase (EVar "p") [ ( PCtor "Pair" [ PVar "a", PVar "b" ], ECtor "Pair" [ EVar "a", EApp (EVar "f") (EVar "b") ] ) ])
        |> total "Maybe.withDefault" [ "d", "m" ] (ECase (EVar "m") [ ( PCtor "Just" [ PVar "v" ], EVar "v" ) , ( PCtor "Nothing" [], EVar "d" )])
        |> total "Maybe.map" [ "f", "m" ] (ECase (EVar "m") [ ( PCtor "Just" [ PVar "v" ], ECtor "Just" [ EApp (EVar "f") (EVar "v") ] ) , ( PCtor "Nothing" [], ECtor "Nothing" [] )])
        |> total "Maybe.andThen" [ "f", "m" ] (ECase (EVar "m") [ ( PCtor "Just" [ PVar "v" ], EApp (EVar "f") (EVar "v") ) , ( PCtor "Nothing" [], ECtor "Nothing" [] )])
        |> total "Maybe.map2" [ "f", "ma", "mb" ] (ECase (EVar "ma") [ ( PCtor "Just" [ PVar "a" ] , ECase (EVar "mb") [ ( PCtor "Just" [ PVar "b" ], ECtor "Just" [ EApp (EApp (EVar "f") (EVar "a")) (EVar "b") ] ) , ( PCtor "Nothing" [], ECtor "Nothing" [] )]) , ( PCtor "Nothing" [], ECtor "Nothing" [] )])
        |> total "Maybe.map3" [ "f", "ma", "mb", "mc" ] (ECase (EVar "ma") [ ( PCtor "Just" [ PVar "a" ] , ECase (EVar "mb") [ ( PCtor "Just" [ PVar "b" ] , ECase (EVar "mc") [ ( PCtor "Just" [ PVar "c" ] , ECtor "Just" [ EApp (EApp (EApp (EVar "f") (EVar "a")) (EVar "b")) (EVar "c") ]) , ( PCtor "Nothing" [], ECtor "Nothing" [] )]) , ( PCtor "Nothing" [], ECtor "Nothing" [] )]) , ( PCtor "Nothing" [], ECtor "Nothing" [] )])
        |> total "List.append" [ "xs", "ys" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EVar "ys" ) , ( PCtor "::" [ PVar "h", PVar "t" ] , ECtor "::" [ EVar "h", EApp (EApp (EGlobal "List.append") (EVar "t")) (EVar "ys") ])])
        |> total "List.length" [ "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EInt 0 ) , ( PCtor "::" [ PWild, PVar "t" ] , EPrim PAdd [ EInt 1, EApp (EGlobal "List.length") (EVar "t") ])])
        |> total "List.map" [ "f", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , ECtor "::" [ EApp (EVar "f") (EVar "h") , EApp (EApp (EGlobal "List.map") (EVar "f")) (EVar "t")])])
        |> total "List.foldl" [ "f", "acc", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EVar "acc" ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EApp (EApp (EApp (EGlobal "List.foldl") (EVar "f")) (EApp (EApp (EVar "f") (EVar "h")) (EVar "acc"))) (EVar "t"))])
        |> total "List.filter" [ "p", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EIf (EApp (EVar "p") (EVar "h")) (ECtor "::" [ EVar "h", EApp (EApp (EGlobal "List.filter") (EVar "p")) (EVar "t") ]) (EApp (EApp (EGlobal "List.filter") (EVar "p")) (EVar "t")))])
        |> total "List.member" [ "x", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EBool False ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EIf (EPrim PEq [ EVar "x", EVar "h" ]) (EBool True) (EApp (EApp (EGlobal "List.member") (EVar "x")) (EVar "t")))])
        |> total "List.isEmpty" [ "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EBool True ) , ( PCtor "::" [ PWild, PWild ], EBool False )])
        |> total "List.reverse" [ "xs" ] (EApp (EApp (EApp (EGlobal "List.foldl") (ELam "h" (ELam "acc" (ECtor "::" [ EVar "h", EVar "acc" ])))) (ECtor "[]" [])) (EVar "xs"))
        |> total "List.foldr" [ "f", "acc", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EVar "acc" ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EApp (EApp (EVar "f") (EVar "h")) (EApp (EApp (EApp (EGlobal "List.foldr") (EVar "f")) (EVar "acc")) (EVar "t")))])
        |> total "List.all" [ "p", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EBool True ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EPrim PAnd [ EApp (EVar "p") (EVar "h"), EApp (EApp (EGlobal "List.all") (EVar "p")) (EVar "t") ])])
        |> total "List.any" [ "p", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], EBool False ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EPrim POr [ EApp (EVar "p") (EVar "h"), EApp (EApp (EGlobal "List.any") (EVar "p")) (EVar "t") ])])
        |> total "List.filterMap" [ "f", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , ECase (EApp (EVar "f") (EVar "h")) [ ( PCtor "Just" [ PVar "v" ] , ECtor "::" [ EVar "v", EApp (EApp (EGlobal "List.filterMap") (EVar "f")) (EVar "t") ]) , ( PCtor "Nothing" [] , EApp (EApp (EGlobal "List.filterMap") (EVar "f")) (EVar "t"))])])
        |> total "List.concatMap" [ "f", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EApp (EApp (EGlobal "List.append") (EApp (EVar "f") (EVar "h"))) (EApp (EApp (EGlobal "List.concatMap") (EVar "f")) (EVar "t")))])
        |> total "List.head" [ "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "Nothing" [] ) , ( PCtor "::" [ PVar "h", PWild ], ECtor "Just" [ EVar "h" ] )])
        |> total "List.repeat" [ "n", "x" ] (EIf (EPrim PLe [ EVar "n", EInt 0 ]) (ECtor "[]" []) (ECtor "::" [ EVar "x", EApp (EApp (EGlobal "List.repeat") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "x") ]))
        |> total "List.take" [ "n", "xs" ] (EIf (EPrim PLe [ EVar "n", EInt 0 ]) (ECtor "[]" []) (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , ECtor "::" [ EVar "h", EApp (EApp (EGlobal "List.take") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "t") ])]))
        |> total "List.drop" [ "n", "xs" ] (EIf (EPrim PLe [ EVar "n", EInt 0 ]) (EVar "xs") (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PWild, PVar "t" ] , EApp (EApp (EGlobal "List.drop") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "t"))]))
        |> total "List.map2" [ "f", "xs", "ys" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "x", PVar "xt" ] , ECase (EVar "ys") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "y", PVar "yt" ] , ECtor "::" [ EApp (EApp (EVar "f") (EVar "x")) (EVar "y") , EApp (EApp (EApp (EGlobal "List.map2") (EVar "f")) (EVar "xt")) (EVar "yt")])])])
        |> total "List.indexedMap" [ "f", "xs" ] (EApp (EApp (EApp (EGlobal "$List.indexedMapFrom") (EVar "f")) (EInt 0)) (EVar "xs"))
        |> total "$List.indexedMapFrom" [ "f", "i", "xs" ] (ECase (EVar "xs") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , ECtor "::" [ EApp (EApp (EVar "f") (EVar "i")) (EVar "h") , EApp (EApp (EApp (EGlobal "$List.indexedMapFrom") (EVar "f")) (EPrim PAdd [ EVar "i", EInt 1 ])) (EVar "t")])])
        |> coll "$Set" [ "s" ] False "Set.toList" [ "s" ] (EVar "s")
        |> coll "$Set" [] True "Set.singleton" [ "k" ] (ECtor "::" [ EVar "k", ECtor "[]" [] ])
        |> coll "$Set" [ "s" ] False "Set.isEmpty" [ "s" ] (EApp (EGlobal "List.isEmpty") (EVar "s"))
        |> coll "$Set" [ "s" ] False "Set.size" [ "s" ] (EApp (EGlobal "List.length") (EVar "s"))
        |> coll "$Set" [] True "Set.fromList" [ "xs" ] (EApp (EApp (EApp (EGlobal "List.foldl") (ELam "x" (ELam "acc" (EApp (EApp (EGlobal "$Set.insert") (EVar "x")) (EVar "acc"))))) (ECtor "[]" [])) (EVar "xs"))
        |> coll "$Set" [ "a", "b" ] True "Set.diff" [ "a", "b" ] (EApp (EApp (EGlobal "List.filter") (ELam "x" (EPrim PNot [ EApp (EApp (EGlobal "$Set.member") (EVar "x")) (EVar "b") ]))) (EVar "a"))
        |> coll "$Set" [ "a", "b" ] True "Set.intersect" [ "a", "b" ] (EApp (EApp (EGlobal "List.filter") (ELam "x" (EApp (EApp (EGlobal "$Set.member") (EVar "x")) (EVar "b")))) (EVar "a"))
        |> coll "$Set" [ "s" ] False "Set.foldl" [ "f", "acc", "s" ] (EApp (EApp (EApp (EGlobal "List.foldl") (EVar "f")) (EVar "acc")) (EVar "s"))
        |> coll "$Dict" [ "d" ] False "Dict.values" [ "d" ] (EApp (EApp (EGlobal "List.map") (ELam "p" (EApp (EGlobal "Tuple.second") (EVar "p")))) (EVar "d"))
        |> coll "$Set" [] True "Set.empty" [] (ECtor "[]" [])
        |> coll "$Set" [ "s" ] False "Set.member" [ "k", "s" ] (EApp (EApp (EGlobal "List.member") (EVar "k")) (EVar "s"))
        |> coll "$Set" [ "s" ] True "Set.insert" [ "k", "s" ] (ECase (EVar "s") [ ( PCtor "[]" [], ECtor "::" [ EVar "k", EVar "s" ] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EIf (EPrim PLt [ EVar "k", EVar "h" ]) (ECtor "::" [ EVar "k", EVar "s" ]) (EIf (EPrim PEq [ EVar "k", EVar "h" ]) (EVar "s") (ECtor "::" [ EVar "h", EApp (EApp (EGlobal "$Set.insert") (EVar "k")) (EVar "t") ])))])
        |> coll "$Set" [ "s" ] True "Set.remove" [ "k", "s" ] (EApp (EApp (EGlobal "List.filter") (ELam "x" (EPrim PNeq [ EVar "x", EVar "k" ]))) (EVar "s"))
        |> coll "$Set" [ "a", "b" ] True "Set.union" [ "a", "b" ] (EApp (EApp (EApp (EGlobal "List.foldl") (ELam "x" (ELam "acc" (EApp (EApp (EGlobal "$Set.insert") (EVar "x")) (EVar "acc"))))) (EVar "b")) (EVar "a"))
        |> coll "$Dict" [] True "Dict.empty" [] (ECtor "[]" [])
        |> coll "$Dict" [] True "Dict.singleton" [ "k", "v" ] (ECtor "::" [ ECtor "Pair" [ EVar "k", EVar "v" ], ECtor "[]" [] ])
        |> coll "$Dict" [ "d" ] False "Dict.isEmpty" [ "d" ] (EApp (EGlobal "List.isEmpty") (EVar "d"))
        |> coll "$Dict" [ "d" ] False "Dict.toList" [ "d" ] (EVar "d")
        |> coll "$Dict" [ "d" ] False "Dict.get" [ "k", "d" ] (ECase (EVar "d") [ ( PCtor "[]" [], ECtor "Nothing" [] ) , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ] , EIf (EPrim PEq [ EVar "k", EVar "ek" ]) (ECtor "Just" [ EVar "ev" ]) (EApp (EApp (EGlobal "$Dict.get") (EVar "k")) (EVar "rest")))])
        |> coll "$Dict" [ "d" ] True "Dict.insert" [ "k", "v", "d" ] (let entry = ECtor "Pair" [ EVar "k", EVar "v" ] in ECase (EVar "d") [ ( PCtor "[]" [], ECtor "::" [ entry, EVar "d" ] ), ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ], EIf (EPrim PLt [ EVar "k", EVar "ek" ]) (ECtor "::" [ entry, EVar "d" ]) (EIf (EPrim PEq [ EVar "k", EVar "ek" ]) (ECtor "::" [ entry, EVar "rest" ]) (ECtor "::" [ ECtor "Pair" [ EVar "ek", EVar "ev" ], EApp (EApp (EApp (EGlobal "$Dict.insert") (EVar "k")) (EVar "v")) (EVar "rest") ]))) ])
        |> coll "$Dict" [ "d" ] True "Dict.remove" [ "k", "d" ] (ECase (EVar "d") [ ( PCtor "[]" [], ECtor "[]" [] ) , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ] , EIf (EPrim PEq [ EVar "k", EVar "ek" ]) (EApp (EApp (EGlobal "$Dict.remove") (EVar "k")) (EVar "rest")) (ECtor "::" [ ECtor "Pair" [ EVar "ek", EVar "ev" ] , EApp (EApp (EGlobal "$Dict.remove") (EVar "k")) (EVar "rest")]))])
        |> coll "$Dict" [ "d" ] False "Dict.member" [ "k", "d" ] (ECase (EApp (EApp (EGlobal "$Dict.get") (EVar "k")) (EVar "d")) [ ( PCtor "Just" [ PWild ], EBool True ) , ( PCtor "Nothing" [], EBool False )])
        |> coll "$Array" [] True "Array.empty" [] (ECtor "[]" [])
        |> coll "$Array" [ "arr" ] False "Array.length" [ "arr" ] (EApp (EGlobal "List.length") (EVar "arr"))
        |> coll "$Array" [ "arr" ] True "Array.push" [ "x", "arr" ] (EApp (EApp (EGlobal "List.append") (EVar "arr")) (ECtor "::" [ EVar "x", ECtor "[]" [] ]))
        |> coll "$Array" [ "arr" ] True "Array.map" [ "f", "arr" ] (EApp (EApp (EGlobal "List.map") (EVar "f")) (EVar "arr"))
        |> coll "$Array" [ "arr" ] False "Array.get" [ "i", "arr" ] (EIf (EPrim PLt [ EVar "i", EInt 0 ]) (ECtor "Nothing" []) (ECase (EVar "arr") [ ( PCtor "[]" [], ECtor "Nothing" [] ) , ( PCtor "::" [ PVar "h", PVar "t" ] , EIf (EPrim PEq [ EVar "i", EInt 0 ]) (ECtor "Just" [ EVar "h" ]) (EApp (EApp (EGlobal "$Array.get") (EPrim PSub [ EVar "i", EInt 1 ])) (EVar "t")))]))
        |> coll "$Dict" [] True "Dict.fromList" [ "xs" ] (EApp (EApp (EApp (EGlobal "List.foldl") (ELam "p" (ELam "d" (ECase (EVar "p") [ ( PCtor "Pair" [ PVar "k", PVar "v" ], EApp (EApp (EApp (EGlobal "$Dict.insert") (EVar "k")) (EVar "v")) (EVar "d") ) ])))) (ECtor "[]" [])) (EVar "xs"))
        |> coll "$Dict" [ "d" ] False "Dict.keys" [ "d" ] (EApp (EApp (EGlobal "List.map") (EGlobal "Tuple.first")) (EVar "d"))
        |> coll "$Dict" [ "d" ] False "Dict.size" [ "d" ] (EApp (EGlobal "List.length") (EVar "d"))
        |> coll "$Dict" [ "d" ] True "Dict.map" [ "f", "d" ] (EApp (EApp (EGlobal "List.map") (ELam "p" (ECase (EVar "p") [ ( PCtor "Pair" [ PVar "k", PVar "v" ], ECtor "Pair" [ EVar "k", EApp (EApp (EVar "f") (EVar "k")) (EVar "v") ] ) ]))) (EVar "d"))
        |> coll "$Dict" [ "d" ] True "Dict.filter" [ "p", "d" ] (EApp (EApp (EGlobal "List.filter") (ELam "e" (ECase (EVar "e") [ ( PCtor "Pair" [ PVar "k", PVar "v" ], EApp (EApp (EVar "p") (EVar "k")) (EVar "v") ) ]))) (EVar "d"))
        |> coll "$Dict" [ "d" ] False "Dict.foldl" [ "f", "acc", "d" ] (EApp (EApp (EApp (EGlobal "List.foldl") (ELam "e" (ELam "a" (ECase (EVar "e") [ ( PCtor "Pair" [ PVar "k", PVar "v" ], EApp (EApp (EApp (EVar "f") (EVar "k")) (EVar "v")) (EVar "a") ) ])))) (EVar "acc")) (EVar "d"))
        |> coll "$Dict" [ "a", "b" ] True "Dict.union" [ "a", "b" ] (EApp (EApp (EApp (EGlobal "List.foldl") (ELam "e" (ELam "acc" (ECase (EVar "e") [ ( PCtor "Pair" [ PVar "k", PVar "v" ], EApp (EApp (EApp (EGlobal "$Dict.insert") (EVar "k")) (EVar "v")) (EVar "acc") ) ])))) (EVar "b")) (EVar "a"))
        |> coll "$Set" [ "s" ] True "Set.filter" [ "f", "s" ] (EApp (EApp (EGlobal "List.filter") (EVar "f")) (EVar "s"))

{-| In call-by-value Elm, literals, lambdas, constructors of values, records of
values, under-applied known functions of values, and bound variables (which
always stand for values) are values.
Top-level 0-arg constants in `prog.funcs` are NOT treated as values until unfolded.
-}
isValue : Program -> Expr -> Bool
isValue prog expr =
    case expr of
        EVar name -> variable name
        EGlobal name ->
            case Dict.get name prog.funcs of
                Just f -> not (List.isEmpty f.params)
                Nothing -> False
        EInt _ -> True
        EWide _ -> True
        EBool _ -> True
        EString _ -> True
        EChar _ -> True
        EUnit -> True
        ELam _ _ -> True
        ECtor "::" [ h, t ] ->
            if isValue prog h then isValue prog t
            else False
        ECtor _ args -> List.all (\a -> isValue prog a) args
        ERecord fields -> fieldNamesUnique fields && List.all (\( _, v ) -> isValue prog v) fields
        EApp fn arg -> isValue prog fn && isValue prog arg && isUnderApplied prog expr

        -- fallback-ok: An expression outside the value grammar is not a value.
        _ -> False

isUnderApplied : Program -> Expr -> Bool
isUnderApplied prog expr =
    let ( head, args ) = unrollApp expr in
    case head of
        EGlobal fname ->
            case Dict.get fname prog.funcs of
                Just f -> List.length args < List.length f.params
                Nothing -> False

        -- fallback-ok: Only a named declaration supplies a known partial arity.
        _ -> False

{-| Conservative check that an expression is guaranteed to evaluate to a value
without diverging: literals, bound variables, total lambdas, constructors /
records / primitives / conditionals / cases of total expressions, and calls to
`isTotal == True` functions (with total callbacks for higher-order prelude ops).
Rejects calls to non-total functions (`loop 0`), diverging lambdas, and
higher-order calls with unknown function variables.
-}
isTotalExpr : Program -> Expr -> Bool
isTotalExpr prog expr = defined prog Nothing expr

{-| A recursive edge may be assumed total only inside the dependency check
for the very declaration whose descent is being proved. Every other edge
must already have been admitted.
-}
dependenciesTotal : Program -> FuncDecl -> Bool
dependenciesTotal prog fn = Set.isEmpty (Set.diff (freeVars fn.body) (Set.fromList fn.params)) && defined prog (Just fn.name) fn.body

defined : Program -> Maybe String -> Expr -> Bool
defined prog recursive expr =
    let
        go = defined prog recursive
        known name =
            case Dict.get name prog.funcs of
                Just f -> f.isTotal || recursive == Just name
                Nothing -> False
    in
    case expr of
        EInt n -> isSafeInt n
        EWide n -> prog.target == Num.EcoNative && I.toSafe n == Nothing
        EVar name -> variable name
        EGlobal name -> known name
        ELam _ body -> go body
        ECtor "::" [ _, _ ] ->
            let ( items, tail ) = listSpine expr in List.all go items && go tail
        ECtor _ args -> List.all go args
        ERecord fields -> fieldNamesUnique fields && List.all (Tuple.second >> go) fields
        EAccess rec _ -> go rec
        EUpdate rec fields -> fieldNamesUnique fields && go rec && List.all (Tuple.second >> go) fields
        ELet _ _ rhs body -> go rhs && go body
        EIf c t f -> go c && go t && go f
        ECase scrut arms -> go scrut && List.all (Tuple.second >> go) arms
        EPrim PModBy [ modulus, value ] -> (Num.totalModulus prog.target || onDomain "Basics.modBy" [ modulus ]) && go modulus && go value
        EPrim PModBy _ -> False
        EPrim op args ->
            List.all go args
                && (not (arithmeticOp op && List.all isIntLiteral args)
                        || evalPrim prog.target op args
                        /= Nothing
                   )
        EApp _ _ ->
            let ( head, args ) = unrollApp expr in
            case head of
                EGlobal name ->
                    case Dict.get name prog.funcs of
                        Nothing -> False
                        Just decl ->
                            (known name || onDomain name args)
                                && List.length args
                                <= List.length decl.params
                                && List.all go args
                                && (case ( callbackArity name, args ) of
                                        ( Just arity, callback :: _ ) -> totalCallback prog arity callback

                                        -- fallback-ok: The call has no callback contract to discharge.
                                        _ -> True
                                   )
                ELam _ _ -> totalCallback prog (List.length args) head && List.all go args

                -- fallback-ok: An unknown callee cannot establish totality.
                _ -> False
        EBool _ -> True
        EString _ -> True
        EChar _ -> True
        EUnit -> True

{-| The modulus is supplied before the dividend in every calling
convention, including a partially applied callback.
-}
onDomain : String -> List Expr -> Bool
onDomain name args =
    case ( name, args ) of
        ( "Basics.modBy", (EInt modulus) :: _ ) -> modulus /= 0 && isSafeInt modulus

        -- fallback-ok: Only the stated literal domain admits a partial primitive.
        _ -> False

{-| Count work before expanding an implicit substitution. A cons spine
is traversed iteratively and does not consume expression nesting depth.
-}
withinTermBudget : Expr -> Bool
withinTermBudget expr = budgetRemaining False expr > 0

{-| An instantiation may use a public operation or a canonical private
value. Never treat a suspended implementation list as evidence of order.
Reductions themselves may contain such intermediate representations.
-}
validWitness : Expr -> Bool
validWitness expr = withinTermBudget expr && validCollections expr

validCollections : Expr -> Bool
validCollections expr =
    let
        walk stack =
            case stack of
                [] -> True
                e :: rest ->
                    case e of
                        ECtor tag args ->
                            if List.member tag [ "$Set", "$Dict" ] && not (List.all (orderedKeys tag Nothing) args) then False
                            else walk (children e ++ rest)
                        -- fallback-ok: Non-collection nodes check their subterms.
                        _ -> walk (children e ++ rest)
    in
    walk [ expr ]

orderedKeys : String -> Maybe Expr -> Expr -> Bool
orderedKeys tag previous items =
    case items of
        ECtor "[]" [] -> True
        ECtor "::" [ item, rest ] ->
            let
                entryKey =
                    case ( tag, item ) of
                        ( "$Dict", ECtor "Pair" [ k, _ ] ) -> Just k
                        ( "$Set", _ ) -> Just item
                        -- fallback-ok: Only Dict pairs and Set items have extractable keys.
                        _ -> Nothing
            in
            case entryKey of
                Just key ->
                    let
                        valid =
                            case previous of
                                Nothing -> compareGround key key == Just EQ
                                Just k -> compareGround k key == Just LT
                    in
                    valid && orderedKeys tag (Just key) rest
                Nothing -> False
        -- fallback-ok: A partial spine does not establish uniqueness.
        _ -> False

budgetRemaining : Bool -> Expr -> Int
budgetRemaining _ expr = budgetWalk 65536 [ ( 1024, expr ) ]

budgetWalk : Int -> List ( Int, Expr ) -> Int
budgetWalk left items =
    if left <= 0 then 0
    else
        case items of
            [] -> left
            ( d, e ) :: rest ->
                if d <= 0 then 0
                else
                    let step = left - 1 in
                    case e of
                        EString s ->
                            let len = String.length s in
                            if step <= len then 0 else budgetWalk (step - len) rest
                        -- fallback-ok: Every remaining term charges one unit and traverses its subterms.
                        _ -> budgetWalk step (List.foldl (\c acc -> ( d - 1, c ) :: acc) rest (children e))

children : Expr -> List Expr
children e =
    case e of
        EPrim _ args -> args
        EApp f a -> [ f, a ]
        ELet _ _ value body -> [ value, body ]
        EIf c a b -> [ c, a, b ]
        ECase value arms -> value :: List.map Tuple.second arms
        ECtor "::" [ _, _ ] ->
            let ( items, tail ) = listSpine e in tail :: items
        ECtor _ items -> items
        ERecord fields -> List.map Tuple.second fields
        EAccess base _ -> [ base ]
        EUpdate base fields -> base :: List.map Tuple.second fields
        ELam _ body -> [ body ]

        -- fallback-ok: Literal and variable leaves have no subterms.
        _ -> []

{-| Bound every intermediate before using exact arithmetic on JavaScript.
Only safe inputs are quantified there. Native words have a wider domain.
-}
magnitudeBound : Num.Target -> Expr -> Maybe Int
magnitudeBound target e =
    case e of
        EInt n ->
            if I.safe n then Just (abs n)
            else Nothing
        EVar _ ->
            if Num.exactRequired target then Just safeMax
            else Nothing
        EPrim op args ->
            operation op args
                |> Maybe.andThen
                    (\( kind, x, y ) ->
                        if kind == Num.Subtract && x == y && Set.foldl (\v ok -> ok && not (String.startsWith "$" v)) True (freeVars x) then Maybe.map (always 0) (magnitudeBound target x)
                        else Num.bound target kind (magnitudeBound target x) (magnitudeBound target y)
                    )

        -- fallback-ok: No bound follows from an opaque term.
        _ -> Nothing

type ArithmeticCache
    = ArithmeticCache InspectInfo SumCache

type alias InspectInfo =
    { recursive : Set String, peers : Dict String (Set String), hasRec : Set String, cached : Set String, arith : Set String, concrete : Set String, firstOrder : Set String }

type TermScan
    = OverBudget
    | Clean
    | HasArith

scanTerm : Set String -> Expr -> TermScan
scanTerm flagged expr =
    if not (withinTermBudget expr) then OverBudget
    else if exprHasFlag False flagged expr then HasArith
    else Clean

exprAny : (Expr -> Bool) -> Expr -> Bool
exprAny pred expr =
    let
        walk stack =
            case stack of
                [] -> False
                e :: rest -> if pred e then True else walk (List.foldl (::) rest (children e))
    in
    walk [ expr ]

exprHasFlag : Bool -> Set String -> Expr -> Bool
exprHasFlag includeInts flagged =
    exprAny
        (\e ->
            case e of
                EInt _ -> includeInts
                EWide _ -> includeInts
                EGlobal name -> Set.member name flagged
                EPrim op _ -> arithmeticOp op || (includeInts && op == PStrLen)
                -- fallback-ok: Other expression heads do not directly contribute flags.
                _ -> False
        )

hasArithCallable : InspectInfo -> Program -> Expr -> Bool
hasArithCallable info prog expr =
    let
        go e =
            case e of
                ELam _ body -> exprHasFlag False info.arith body
                EGlobal name ->
                    Set.member name info.arith
                        && (case Dict.get name prog.funcs of
                                Just f -> not (List.isEmpty f.params)
                                Nothing -> True
                           )
                EApp _ _ ->
                    let ( h, xs ) = unrollApp e in
                    case h of
                        EGlobal name ->
                            case Dict.get name prog.funcs of
                                Just f ->
                                    (List.length xs < List.length f.params && Set.member name info.arith) || List.any go xs
                                Nothing -> Set.member name info.arith || List.any go xs
                        -- fallback-ok: Computed call heads check both head and arguments for callable payloads.
                        _ -> go h || List.any go xs
                -- fallback-ok: Compound expressions check their subterms for callable arithmetic payloads.
                _ -> List.any go (children e)
    in
    go expr

returnSort : Int -> Sort -> Maybe Sort
returnSort arity sort =
    if arity <= 0 then Just sort
    else
        case sort of
            Named "->" [ _, rest ] -> returnSort (arity - 1) rest
            -- fallback-ok: Insufficient arrow stages yield no definite return sort.
            _ -> Nothing

isFirstOrderSort : Program -> Bool -> Set String -> Sort -> Bool
isFirstOrderSort prog inCtor seen sort =
    let
        ctorFields arity s =
            if arity <= 0 then Just []
            else
                case s of
                    Named "->" [ arg, rest ] -> Maybe.map ((::) arg) (ctorFields (arity - 1) rest)
                    -- fallback-ok: Malformed constructor signature fails closed.
                    _ -> Nothing
    in
    case sort of
        Named "->" _ -> False
        Named name args ->
            if List.member name [ "Int", "Bool", "String", "Char", "Unit", "Order" ] then True
            else if List.member name [ "List", "Maybe", "Result", "Pair", "Triple", "Set", "Set.Set", "Dict", "Dict.Dict", "Array", "Array.Array" ] then List.all (isFirstOrderSort prog inCtor seen) args
            else if not (List.all (isFirstOrderSort prog inCtor seen) args) then False
            else if Set.member name seen then True
            else
                case Dict.get name prog.types of
                    Nothing -> False
                    Just decl ->
                        let nextSeen = Set.insert name seen in
                        List.all
                            (\ctor ->
                                case Dict.get ctor.name prog.constructors |> Maybe.andThen (ctorFields ctor.arity) of
                                    Just fs -> List.all (isFirstOrderSort prog True nextSeen) fs
                                    Nothing -> False
                            )
                            decl.ctors
        Fields Nothing fs -> List.all (Tuple.second >> isFirstOrderSort prog inCtor seen) fs
        Generic _ -> inCtor
        Restricted _ _ -> inCtor
        -- fallback-ok: Open records and rigid/uninstantiated return type variables may hold functions.
        _ -> False

buildInfo : Program -> Dict String FuncDecl -> InspectInfo
buildInfo prog funcs =
    let
        addNames group set = List.foldl (\fn -> Set.insert fn.name) set group
        emptyInfo = { recursive = Set.empty, peers = Dict.empty, hasRec = Set.empty, cached = Set.empty, arith = Set.empty, concrete = Set.empty, firstOrder = Set.empty }
        isCacheWorthy fn =
            not (List.isEmpty fn.params)
                && (budgetRemaining False fn.body < 65516
                        || (case fn.body of
                                ECase _ (_ :: _ :: _) -> True
                                -- fallback-ok: Only multi-arm case or medium/large functions benefit from call memoization.
                                _ -> False
                           )
                   )
        checkFirstOrder fn =
            List.member fn.name [ "List.length", "Set.size", "$Set.size", "Dict.size", "Array.length" ]
                || (case Dict.get fn.name prog.signatures |> Maybe.andThen (returnSort (List.length fn.params)) of
                        Just ret -> isFirstOrderSort prog False Set.empty ret
                        Nothing -> False
                   )
        foldGroup group info =
            let
                isRec =
                    case group of
                        [ fn ] -> Set.member fn.name (globals fn.body)
                        -- fallback-ok: Multi-node SCCs are mutually recursive; empty SCCs cannot occur.
                        _ -> not (List.isEmpty group)
                isMutual = List.length group > 1
                groupSet = if isMutual then addNames group Set.empty else Set.empty
            in
            { recursive = if isRec then addNames group info.recursive else info.recursive
            , peers = if isMutual then List.foldl (\fn -> Dict.insert fn.name groupSet) info.peers group else info.peers
            , hasRec = if isRec || List.any (\fn -> not (Set.isEmpty (Set.intersect (globals fn.body) info.hasRec))) group then addNames group info.hasRec else info.hasRec
            , cached = List.foldl (\fn acc -> if isCacheWorthy fn then Set.insert fn.name acc else acc) info.cached group
            , arith = if List.any (\fn -> exprHasFlag False info.arith fn.body) group then addNames group info.arith else info.arith
            , concrete = if List.any (\fn -> exprHasFlag True info.concrete fn.body) group then addNames group info.concrete else info.concrete
            , firstOrder = List.foldl (\fn acc -> if checkFirstOrder fn then Set.insert fn.name acc else acc) info.firstOrder group
            }
    in
    List.foldl foldGroup emptyInfo (Graph.components globals funcs)

collectReachable : Program -> Expr -> Maybe (Dict String FuncDecl)
collectReachable prog expr =
    let
        collect pending anyArith acc =
            case pending of
                [] -> if anyArith then Just acc else Nothing
                name :: rest ->
                    if Dict.member name acc then collect rest anyArith acc
                    else
                        case Dict.get name prog.funcs of
                            Just fn -> collect (Set.toList (globals fn.body) ++ rest) (anyArith || exprHasFlag False Set.empty fn.body) (Dict.insert name fn acc)
                            Nothing -> collect rest anyArith acc
    in
    collect (Set.toList (globals expr)) (exprHasFlag False Set.empty expr) Dict.empty

{-| Precompute per-program recursion and arithmetic metadata. -}
buildArithmeticCache : Program -> ArithmeticCache
buildArithmeticCache prog = ArithmeticCache (if prog.target == Num.EcoNative then buildInfo prog Dict.empty else buildInfo prog prog.funcs) { exact = Dict.empty, table = Dict.empty }

{-| Inspect strict operands, delayed bodies and reachable alternatives
again after specialization. A failed concrete operation blocks the proof.
-}
safeArithmetic : Program -> Expr -> Bool
safeArithmetic prog expr =
    if not (withinTermBudget expr) then False
    else if prog.target == Num.EcoNative then True
    else
        case collectReachable prog expr of
            Nothing -> True
            Just reach -> safeArithmeticRun (buildInfo prog reach) prog expr

safeArithmeticCached : ArithmeticCache -> Program -> Expr -> Bool
safeArithmeticCached cache prog expr = Tuple.first (safeArithmeticWithCache cache prog expr)

safeArithmeticWithCache : ArithmeticCache -> Program -> Expr -> ( Bool, ArithmeticCache )
safeArithmeticWithCache ((ArithmeticCache info sums) as cache) prog expr =
    if prog.target == Num.EcoNative then ( withinTermBudget expr, cache )
    else
        case scanTerm info.arith expr of
            OverBudget -> ( False, cache )
            Clean -> ( True, cache )
            HasArith ->
                case safeArithmeticBudget 262144 4194303 sums info prog expr of
                    Just nextSums -> ( True, ArithmeticCache info nextSums )
                    Nothing -> ( False, cache )

type IntervalResult
    = IntervalBounded Int Int
    | IntervalOverflow
    | IntervalUnknown

type LinBounds
    = LinPos
    | LinNeg
    | LinBoth
    | WidePos
    | WideNeg
    | WideBoth

linPair : LinBounds -> ( Bool, Int, Int )
linPair lb =
    case lb of
        LinPos -> ( True, 0, 1048575 )
        LinNeg -> ( True, -1048575, 0 )
        LinBoth -> ( True, -1048575, 1048575 )
        WidePos -> ( True, 0, 2097152 )
        WideNeg -> ( True, -2097152, 0 )
        WideBoth -> ( True, -2097152, 2097152 )

mkLin : Int -> Int -> SlotSpec
mkLin lo hi =
    if lo >= -1048575 && hi <= 1048575 then
        if lo >= 0 then LinSlot LinPos else if hi <= 0 then LinSlot LinNeg else LinSlot LinBoth
    else if lo >= 0 then LinSlot WidePos else if hi <= 0 then LinSlot WideNeg else LinSlot WideBoth

rangeOf : SlotSpec -> Maybe ( Bool, Int, Int )
rangeOf sp =
    case sp of
        RangeSlot lo hi -> Just ( False, lo, hi )
        LinSlot lb -> Just (linPair lb)
        -- fallback-ok: Non-range slots carry no interval bounds.
        _ -> Nothing

type SlotSpec
    = ExactSlot String Expr
    | RangeSlot Int Int
    | LinSlot LinBounds
    | CtorSlot String (List SlotSpec)
    | RecordSlot (List ( String, SlotSpec ))
    | ListSlot SlotSpec
    | OptSlot Bool (List SlotSpec)
    | UnionSlot (List SlotSpec)
    | AnySlot

type VisitHistory
    = Seen (List (List Expr))
    | Fixed Int (List SlotSpec)

slotKey : SlotSpec -> String
slotKey spec =
    case spec of
        ExactSlot k _ -> "E:" ++ k
        RangeSlot lo hi -> "R:" ++ String.fromInt lo ++ ":" ++ String.fromInt hi
        LinSlot LinPos -> "LP"
        LinSlot LinNeg -> "LN"
        LinSlot LinBoth -> "LB"
        LinSlot WidePos -> "WP"
        LinSlot WideNeg -> "WN"
        LinSlot WideBoth -> "WB"
        CtorSlot tag subs -> packKey ("C:" ++ tag) (List.map slotKey subs)
        RecordSlot fs -> packKey "K" (List.map (\( k, s ) -> k ++ ":" ++ slotKey s) fs)
        ListSlot el -> "L:" ++ slotKey el
        OptSlot isMaybe subs -> packKey (if isMaybe then "M" else "O") (List.map slotKey subs)
        UnionSlot subs -> packKey "U" (List.map slotKey subs)
        AnySlot -> "*"

historySig : Dict String ( Int, Int ) -> Dict String VisitHistory -> String
historySig bounds hist =
    Dict.foldl
        (\k v acc ->
            acc
                ++ "|"
                ++ k
                ++ ":"
                ++ (case v of
                        Seen xs -> "S" ++ String.join ";" (List.map (List.map (shapeKeyWith bounds) >> String.join ",") xs)
                        Fixed _ specs -> "F:" ++ String.join "," (List.map slotKey specs)
                   )
        )
        ""
        hist

openSymbolic : InspectInfo -> Program -> Dict String ( Int, Int ) -> Expr -> Bool
openSymbolic info prog bounds a =
    case a of
        EVar v -> not (Dict.member v bounds)
        EInt _ -> False
        EWide _ -> False
        EBool _ -> False
        ELam _ _ -> False
        ECtor _ _ -> False
        ERecord _ -> False
        -- fallback-ok: Open stuck expressions depending on at least one unconstrained free variable carry no concrete value.
        _ -> evalInterval bounds a == IntervalUnknown && not (hasArithCallable info prog a) && Set.foldl (\v ok -> ok || not (Dict.member v bounds)) False (freeVars a)

plainData : InspectInfo -> Program -> Dict String ( Int, Int ) -> Expr -> Bool
plainData info prog bounds a =
    case a of
        EVar v -> not (Dict.member v bounds)
        ECtor _ xs -> List.all (plainData info prog bounds) xs
        ERecord fs -> List.all (Tuple.second >> plainData info prog bounds) fs
        EPrim op _ ->
            (List.member op [ PEq, PNeq, PLt, PLe, PGt, PGe, PNot ] && not (hasArithCallable info prog a))
                || (not (exprHasFlag True info.concrete a) && not (hasArithCallable info prog a) && evalInterval bounds a == IntervalUnknown)
                || openSymbolic info prog bounds a
        -- fallback-ok: Pure data without concrete/bounded integers or arithmetic callables can widen safely.
        _ -> (not (exprHasFlag True info.concrete a) && not (hasArithCallable info prog a) && evalInterval bounds a == IntervalUnknown) || openSymbolic info prog bounds a

sortedFields : List ( String, a ) -> List ( String, a )
sortedFields fs = Dict.toList (Dict.fromList fs)

matchesSlot : InspectInfo -> Program -> Dict String ( Int, Int ) -> SlotSpec -> Expr -> Bool
matchesSlot info prog bounds spec a =
    case spec of
        ExactSlot k _ -> shapeKeyWith bounds a == k
        AnySlot -> plainData info prog bounds a
        RecordSlot sfs ->
            case a of
                ERecord fs ->
                    let ordered = sortedFields fs in List.map Tuple.first ordered == List.map Tuple.first sfs && List.all identity (List.map2 (\( _, sp ) ( _, v ) -> matchesSlot info prog bounds sp v) sfs ordered)
                -- fallback-ok: Record slots only match records with identical fields.
                _ -> False
        ListSlot elemSpec ->
            case a of
                ECtor "[]" [] -> True
                ECtor "::" [ _, _ ] ->
                    let ( items, tail ) = listSpine a in List.all (matchesSlot info prog bounds elemSpec) items && (tail == ECtor "[]" [] || openSymbolic info prog bounds tail)
                -- fallback-ok: List slots also accept open symbolic list expressions.
                _ -> openSymbolic info prog bounds a
        OptSlot True subs ->
            case a of
                ECtor "Nothing" [] -> True
                ECtor "Just" xs -> sameLength xs subs && List.all identity (List.map2 (matchesSlot info prog bounds) subs xs)
                -- fallback-ok: Maybe slots only match Nothing or Just with matching payload.
                _ -> False
        OptSlot False subs ->
            case a of
                ECtor "Err" xs -> List.all (plainData info prog bounds) xs
                ECtor "Ok" xs -> sameLength xs subs && List.all identity (List.map2 (matchesSlot info prog bounds) subs xs)
                -- fallback-ok: Result slots only match plain Err or Ok with matching payload.
                _ -> False
        UnionSlot subs -> List.any (\sub -> matchesSlot info prog bounds sub a) subs
        CtorSlot tag subs ->
            case a of
                ECtor c xs -> c == tag && sameLength xs subs && List.all identity (List.map2 (matchesSlot info prog bounds) subs xs)
                -- fallback-ok: Single-constructor collection wrappers match unconstrained open variables when their payload does.
                _ ->
                    case ( tag, subs ) of
                        ( "$Array", [ ListSlot el ] ) -> openSymbolic info prog bounds a && matchesSlot info prog Dict.empty el (EVar "$")
                        -- fallback-ok: Other constructor slots only match the same constructor.
                        _ -> False
        RangeSlot lo hi ->
            case evalInterval bounds a of
                IntervalOverflow -> False
                IntervalBounded aLo aHi -> lo <= aLo && aHi <= hi
                IntervalUnknown -> openSymbolic info prog bounds a
        LinSlot lb ->
            let ( lin, lo, hi ) = linPair lb in
            case evalInterval bounds a of
                IntervalOverflow -> False
                IntervalBounded aLo aHi -> (lo <= aLo && aHi <= hi) || (lin && aLo >= lo - 8 && aHi <= hi + 8)
                IntervalUnknown -> openSymbolic info prog bounds a

type alias SelfSummary =
    { key : String, specs : List SlotSpec, ret : Maybe SlotSpec }

type alias InspectState =
    { history : Dict String VisitHistory, bounds : Dict String ( Int, Int ), nextId : Int, selfSum : Maybe SelfSummary, active : Set String }

toSlot : Dict String ( Int, Int ) -> Expr -> SlotSpec
toSlot bounds p =
    case p of
        EVar v ->
            case Dict.get v bounds of
                Just ( lo, hi ) ->
                    if lo == 0 && hi == 1048575 then LinSlot LinPos
                    else if lo == -1048575 && hi == 0 then LinSlot LinNeg
                    else if lo == -1048575 && hi == 1048575 then LinSlot LinBoth
                    else RangeSlot lo hi
                Nothing -> ExactSlot "?" p
        EPrim op _ ->
            if List.member op [ PEq, PNeq, PLt, PLe, PGt, PGe, PNot ] then AnySlot
            else ExactSlot (shapeKeyWith bounds p) p
        -- fallback-ok: Other initial arguments start as exact slots.
        _ -> ExactSlot (shapeKeyWith bounds p) p

type UnionDepth
    = U0
    | U1
    | U2
    | UMore

uMax : UnionDepth -> UnionDepth -> UnionDepth
uMax a b =
    case ( a, b ) of
        ( UMore, _ ) -> UMore
        ( _, UMore ) -> UMore
        ( U2, _ ) -> U2
        ( _, U2 ) -> U2
        ( U1, _ ) -> U1
        ( _, U1 ) -> U1
        -- fallback-ok: Only U0 with U0 yields U0.
        _ -> U0

unionDepth : SlotSpec -> UnionDepth
unionDepth sp =
    let
        inc d =
            case d of
                U0 -> U1
                U1 -> U2
                -- fallback-ok: Depths U2 and UMore saturate at UMore.
                _ -> UMore
    in
    case sp of
        UnionSlot xs -> inc (List.foldl (\x acc -> uMax acc (unionDepth x)) U0 xs)
        RecordSlot fs -> List.foldl (\( _, x ) acc -> uMax acc (unionDepth x)) U0 fs
        CtorSlot _ xs -> List.foldl (\x acc -> uMax acc (unionDepth x)) U0 xs
        OptSlot _ xs -> List.foldl (\x acc -> uMax acc (unionDepth x)) U0 xs
        ListSlot el -> unionDepth el
        -- fallback-ok: Leaf slots contain no UnionSlot nodes.
        _ -> U0

bindWide : Program -> List String -> List Expr -> Expr -> Expr
bindWide prog params vals body =
    let
        ( binds, lets ) =
            List.foldr
                (\( p, v ) ( bs, ls ) ->
                    if isValue prog v then ( ( p, v ) :: bs, ls )
                    else ( ( p, EVar ("$w_" ++ p) ) :: bs, ( "$w_" ++ p, v ) :: ls )
                )
                ( [], [] )
                (List.map2 Tuple.pair params vals)
    in
    List.foldr (\( w, v ) acc -> ELet w Nothing v acc) (substMany binds body) lets

slotSubsumes : SlotSpec -> SlotSpec -> Bool
slotSubsumes a b =
    if a == b then True
    else
        case ( rangeOf a, rangeOf b ) of
            ( Just ( lin, lo, hi ), Just ( _, aLo, aHi ) ) -> (lo <= aLo && aHi <= hi) || (lin && aLo >= lo - 8 && aHi <= hi + 8)
            -- fallback-ok: Non-range slots compare structurally.
            _ ->
                case ( a, b ) of
                    ( AnySlot, ExactSlot _ _ ) -> False
                    -- fallback-ok: AnySlot is the top element of the first-order safe return slot lattice.
                    ( AnySlot, _ ) -> True
                    ( RecordSlot fs1, RecordSlot fs2 ) -> List.map Tuple.first fs1 == List.map Tuple.first fs2 && List.all identity (List.map2 (\( _, s1 ) ( _, s2 ) -> slotSubsumes s1 s2) fs1 fs2)
                    ( CtorSlot t1 xs1, CtorSlot t2 xs2 ) -> t1 == t2 && sameLength xs1 xs2 && List.all identity (List.map2 slotSubsumes xs1 xs2)
                    ( OptSlot m1 xs1, OptSlot m2 xs2 ) -> m1 == m2 && sameLength xs1 xs2 && List.all identity (List.map2 slotSubsumes xs1 xs2)
                    ( ListSlot e1, ListSlot e2 ) -> slotSubsumes e1 e2
                    ( UnionSlot xs1, UnionSlot xs2 ) -> List.all (\y -> List.any (\x -> slotSubsumes x y) xs1) xs2
                    ( UnionSlot xs1, _ ) -> List.any (\x -> slotSubsumes x b) xs1
                    -- fallback-ok: Distinct slot shapes are not subsumed.
                    _ -> False

widenSlot : SlotSpec -> SlotSpec -> Maybe SlotSpec
widenSlot a b =
    if slotSubsumes a b then Just a
    else
        let
            widenMany xs ys =
                if sameLength xs ys then List.foldr (\( x, y ) acc -> Maybe.map2 (::) (widenSlot x y) acc) (Just []) (List.map2 Tuple.pair xs ys)
                else Nothing
        in
        case ( rangeOf a, rangeOf b ) of
            ( Just ( _, lo, hi ), Just ( _, aLo, aHi ) ) ->
                if inLim4 lo hi aLo aHi then
                    if aLo >= 0 && aLo < lo && aHi <= hi then Just (RangeSlot 0 hi)
                    else if aHi <= 0 && aHi > hi && aLo >= lo then Just (RangeSlot lo 0)
                    else if isLinearStep lo hi aLo aHi then Just (mkLin (min lo aLo) (max hi aHi))
                    else Just (RangeSlot (min lo aLo) (max hi aHi))
                else Nothing
            -- fallback-ok: Non-range slots widen structurally.
            _ ->
                case ( a, b ) of
                    ( RecordSlot fs1, RecordSlot fs2 ) ->
                        if List.map Tuple.first fs1 == List.map Tuple.first fs2 then
                            widenMany (List.map Tuple.second fs1) (List.map Tuple.second fs2) |> Maybe.map (\ss -> RecordSlot (List.map2 Tuple.pair (List.map Tuple.first fs1) ss))
                        else Nothing
                    ( CtorSlot t1 xs1, CtorSlot t2 xs2 ) ->
                        if t1 == t2 then widenMany xs1 xs2 |> Maybe.map (CtorSlot t1)
                        else if t1 == "Nothing" && t2 == "Just" then Just (OptSlot True xs2)
                        else if t1 == "Just" && t2 == "Nothing" then Just (OptSlot True xs1)
                        else if t1 == "Err" && t2 == "Ok" then Just (OptSlot False xs2)
                        else if t1 == "Ok" && t2 == "Err" then Just (OptSlot False xs1)
                        else Just (UnionSlot [ a, b ])
                    ( OptSlot m1 xs1, OptSlot m2 xs2 ) ->
                        if m1 == m2 then widenMany xs1 xs2 |> Maybe.map (OptSlot m1) else Nothing
                    ( OptSlot m1 xs1, CtorSlot t2 xs2 ) ->
                        if (m1 && t2 == "Nothing") || (not m1 && t2 == "Err") then Just a
                        else if (m1 && t2 == "Just") || (not m1 && t2 == "Ok") then widenMany xs1 xs2 |> Maybe.map (OptSlot m1)
                        else Nothing
                    ( ListSlot e1, ListSlot e2 ) -> widenSlot e1 e2 |> Maybe.map ListSlot
                    ( ListSlot _, CtorSlot "[]" [] ) -> Just a
                    ( CtorSlot "[]" [], ListSlot _ ) -> Just b
                    ( UnionSlot xs1, UnionSlot xs2 ) ->
                        let
                            widenUnion rev a1 a2 =
                                case ( a1, a2 ) of
                                    ( [], rest ) -> Just (List.reverse rev ++ rest)
                                    ( x :: xr, y :: yr ) ->
                                        case widenSlot x y of
                                            Just w -> widenUnion (w :: rev) xr yr
                                            Nothing -> Nothing
                                    -- fallback-ok: Union widening requires the new union to be at least as long as the previous one.
                                    _ -> Nothing
                        in
                        widenUnion [] xs1 xs2 |> Maybe.map UnionSlot
                    ( UnionSlot xs1, _ ) -> widenSlot a (UnionSlot [ b ])
                    ( _, UnionSlot _ ) -> widenSlot (UnionSlot [ a ]) b
                    ( AnySlot, _ ) -> if slotSubsumes AnySlot b then Just AnySlot else Just (UnionSlot [ AnySlot, b ])
                    ( _, AnySlot ) -> if slotSubsumes AnySlot a then Just AnySlot else Just (UnionSlot [ a, AnySlot ])
                    -- fallback-ok: Incompatible return shapes fail closed.
                    _ -> Nothing

type alias BoundState = { bounds : Dict String ( Int, Int ), nextId : Int }
getPool : InspectState -> BoundState
getPool st = { bounds = st.bounds, nextId = st.nextId }
putPool : BoundState -> InspectState -> InspectState
putPool p st = { st | bounds = p.bounds, nextId = p.nextId }
allocRange : Int -> Int -> BoundState -> ( SlotSpec, Expr, BoundState )
allocRange lo hi cur = let v = "$r" ++ String.fromInt cur.nextId in ( RangeSlot lo hi, EVar v, { bounds = Dict.insert v ( lo, hi ) cur.bounds, nextId = cur.nextId + 1 } )

slotExpr : SlotSpec -> BoundState -> ( Expr, BoundState )
slotExpr sp cur =
    case sp of
        ExactSlot _ e0 -> ( e0, cur )
        RangeSlot lo hi -> let ( _, v, s1 ) = allocRange lo hi cur in ( v, s1 )
        LinSlot lb -> let ( _, lo, hi ) = linPair lb in let ( _, v, s1 ) = allocRange lo hi cur in ( v, s1 )
        AnySlot -> ( EVar "$", cur )
        ListSlot elemSpec ->
            let ( v0, s1 ) = slotExpr elemSpec cur in ( EIf (EVar "$c0") (ECtor "[]" []) (ECtor "::" [ v0, EVar "$tail" ]), s1 )
        RecordSlot sfs ->
            let ( revFs, s1 ) = List.foldl (\( k, sub ) ( acc, c ) -> let ( v, c2 ) = slotExpr sub c in ( ( k, v ) :: acc, c2 )) ( [], cur ) sfs in ( ERecord (List.reverse revFs), s1 )
        OptSlot isMaybe subs ->
            let ( revVs, s1 ) = List.foldl (\sub ( acc, c ) -> let ( v, c2 ) = slotExpr sub c in ( v :: acc, c2 )) ( [], cur ) subs in
            if isMaybe then ( EIf (EVar "$m") (ECtor "Nothing" []) (ECtor "Just" (List.reverse revVs)), s1 )
            else ( EIf (EVar "$m") (ECtor "Err" [ EVar "$" ]) (ECtor "Ok" (List.reverse revVs)), s1 )
        UnionSlot subs ->
            case subs of
                [] -> ( EVar "$", cur )
                s0 :: more ->
                    let ( e0, s1 ) = slotExpr s0 cur in List.foldl (\sub ( acc, c ) -> let ( e1, c2 ) = slotExpr sub c in ( EIf (EVar "$u") acc e1, c2 )) ( e0, s1 ) more
        CtorSlot tag subs ->
            let ( revVs, s1 ) = List.foldl (\sub ( acc, c ) -> let ( v, c2 ) = slotExpr sub c in ( v :: acc, c2 )) ( [], cur ) subs in ( ECtor tag (List.reverse revVs), s1 )

sameLength : List a -> List b -> Bool
sameLength xs ys =
    case ( xs, ys ) of
        ( [], [] ) -> True
        ( _ :: xt, _ :: yt ) -> sameLength xt yt
        -- fallback-ok: Lists of different lengths cannot match.
        _ -> False

min4 : Int -> Int -> Int -> Int -> Int
min4 a b c d = min (min a b) (min c d)
max4 : Int -> Int -> Int -> Int -> Int
max4 a b c d = max (max a b) (max c d)
fewerThan4 : List a -> Bool
fewerThan4 xs =
    case xs of
        _ :: _ :: _ :: _ :: _ -> False
        -- fallback-ok: Lists with fewer than four elements allow another union branch.
        _ -> True

joinSpecs : SlotSpec -> SlotSpec -> Maybe SlotSpec
joinSpecs spec s2 =
    let
        joinMany ss xs =
            if sameLength ss xs then List.foldr (\( s, x ) acc -> Maybe.map2 (::) (joinSpecs s x) acc) (Just []) (List.map2 Tuple.pair ss xs)
            else Nothing
        isAllAny xs = List.all ((==) AnySlot) xs
        joinDirect sp =
            case ( sp, s2 ) of
                ( AnySlot, _ ) -> Just AnySlot
                ( RangeSlot lo hi, RangeSlot aLo aHi ) ->
                    let ( lo2, hi2 ) = ( min lo aLo, max hi aHi ) in
                    if lo2 >= 0 && hi2 > 1048575 && hi2 <= 1048583 then Just (LinSlot LinPos)
                    else if hi2 <= 0 && lo2 < -1048575 && lo2 >= -1048583 then Just (LinSlot LinNeg)
                    else Just (RangeSlot lo2 hi2)
                ( RangeSlot _ _, AnySlot ) -> Just AnySlot
                ( LinSlot lb, _ ) ->
                    case rangeOf s2 of
                        Just ( _, aLo, aHi ) ->
                            let ( lin, lo, hi ) = linPair lb
                                ( lo2, hi2 ) = ( min lo aLo, max hi aHi )
                            in
                            if lin then
                                if lo2 >= 0 && hi2 <= 1048583 then Just (LinSlot LinPos)
                                else if hi2 <= 0 && lo2 >= -1048583 then Just (LinSlot LinNeg)
                                else if lo2 >= -1048583 && hi2 <= 1048583 then Just (LinSlot LinBoth)
                                else Just AnySlot
                            else if inLim2 lo2 hi2 then Just (RangeSlot lo2 hi2)
                            else Just AnySlot
                        Nothing -> if s2 == AnySlot then Just AnySlot else Nothing
                ( RangeSlot _ _, LinSlot _ ) -> joinSpecs s2 sp
                ( RecordSlot sfs, RecordSlot afs ) ->
                    if List.map Tuple.first sfs == List.map Tuple.first afs then
                        joinMany (List.map Tuple.second sfs) (List.map Tuple.second afs) |> Maybe.map (\ss -> RecordSlot (List.map2 Tuple.pair (List.map Tuple.first sfs) ss))
                    else Nothing
                ( ListSlot e1, ListSlot e2 ) -> joinSpecs e1 e2 |> Maybe.map ListSlot
                ( ListSlot _, CtorSlot "[]" [] ) -> Just sp
                ( ListSlot _, AnySlot ) -> Just sp
                ( CtorSlot "[]" [], ListSlot _ ) -> Just s2
                ( OptSlot m1 subs1, OptSlot m2 subs2 ) -> if m1 == m2 then joinMany subs1 subs2 |> Maybe.map (OptSlot m1) else Nothing
                ( OptSlot True subs, CtorSlot "Nothing" [] ) -> Just (OptSlot True subs)
                ( OptSlot True subs, CtorSlot "Just" xs ) -> joinMany subs xs |> Maybe.map (OptSlot True)
                ( OptSlot True [ sub ], AnySlot ) -> joinSpecs sub AnySlot |> Maybe.map (\s -> OptSlot True [ s ])
                ( OptSlot False subs, CtorSlot "Err" xs ) -> if isAllAny xs then Just (OptSlot False subs) else Nothing
                ( OptSlot False subs, CtorSlot "Ok" xs ) -> joinMany subs xs |> Maybe.map (OptSlot False)
                ( OptSlot False [ sub ], AnySlot ) -> joinSpecs sub AnySlot |> Maybe.map (\s -> OptSlot False [ s ])
                ( CtorSlot "Nothing" [], OptSlot True _ ) -> Just s2
                ( CtorSlot "Err" xs, OptSlot False _ ) -> if isAllAny xs then Just s2 else Nothing
                ( CtorSlot "Just" xs, OptSlot True subs ) -> joinMany subs xs |> Maybe.map (OptSlot True)
                ( CtorSlot "Ok" xs, OptSlot False subs ) -> joinMany subs xs |> Maybe.map (OptSlot False)
                ( CtorSlot tag subs, CtorSlot c xs ) ->
                    if c == tag then joinMany subs xs |> Maybe.map (CtorSlot tag)
                    else if tag == "Just" && c == "Nothing" && List.isEmpty xs then Just (OptSlot True subs)
                    else if tag == "Nothing" && c == "Just" then Just (OptSlot True xs)
                    else if tag == "Ok" && c == "Err" && isAllAny xs then Just (OptSlot False subs)
                    else if tag == "Err" && c == "Ok" && isAllAny subs then Just (OptSlot False xs)
                    else if isAllAny subs && isAllAny xs then Just AnySlot
                    else Nothing
                ( CtorSlot _ _, AnySlot ) -> Just AnySlot
                ( RecordSlot _, AnySlot ) -> Just AnySlot
                -- fallback-ok: Distinct compatible shapes lift into a bounded UnionSlot.
                _ -> Nothing
        insertOne items x =
            let
                step item ( merged, acc ) =
                    if merged then ( True, item :: acc )
                    else
                        case joinSpecs item x of
                            Just (UnionSlot _) -> ( False, item :: acc )
                            Just m -> ( True, m :: acc )
                            Nothing -> ( False, item :: acc )
                ( didMerge, nextItems ) = List.foldr step ( False, [] ) items
            in
            if didMerge then
                let u = UnionSlot nextItems in
                if unionDepth u /= UMore then Just u else Nothing
            else if fewerThan4 items then
                let u = UnionSlot (x :: items) in
                if unionDepth u /= UMore then Just u else Nothing
            else Nothing
    in
    case ( spec, s2 ) of
        ( UnionSlot items, UnionSlot items2 ) -> List.foldl (\x acc -> Maybe.andThen (\u -> joinSpecs u x) acc) (Just (UnionSlot items)) items2
        ( UnionSlot items, _ ) -> insertOne items s2
        ( _, UnionSlot items ) -> insertOne items spec
        -- fallback-ok: Non-union slots try direct join before lifting into UnionSlot.
        _ ->
            case joinDirect spec of
                Just merged -> if unionDepth merged /= UMore then Just merged else Nothing
                Nothing ->
                    let u = UnionSlot [ spec, s2 ] in
                    if unionDepth u /= UMore then Just u else Nothing

toReturnSlot : InspectInfo -> Program -> Dict String ( Int, Int ) -> Expr -> Maybe SlotSpec
toReturnSlot info prog bounds expr =
    if hasArithCallable info prog expr then Nothing
    else
        case evalInterval bounds expr of
            IntervalOverflow -> Nothing
            IntervalBounded lo hi ->
                if lo == 0 && hi >= 1048575 && hi <= 1048583 then Just (LinSlot LinPos)
                else if hi == 0 && lo <= -1048575 && lo >= -1048583 then Just (LinSlot LinNeg)
                else if lo == 0 && hi >= 2097152 && hi <= 2097160 then Just (LinSlot WidePos)
                else if hi == 0 && lo <= -2097152 && lo >= -2097160 then Just (LinSlot WideNeg)
                else Just (RangeSlot lo hi)
            IntervalUnknown ->
                case expr of
                    ECtor "Nothing" [] -> Just (CtorSlot "Nothing" [])
                    ECtor "[]" [] -> Just (CtorSlot "[]" [])
                    ECtor "Err" xs -> if List.all (plainData info prog bounds) xs then Just (CtorSlot "Err" (List.map (\_ -> AnySlot) xs)) else Nothing
                    ECtor "::" [ _, _ ] ->
                        if plainData info prog bounds expr then Just AnySlot
                        else
                            let ( items, tail ) = listSpine expr in
                            if tail == ECtor "[]" [] || openSymbolic info prog bounds tail then
                                case List.foldr (\x acc -> Maybe.map2 (::) (toReturnSlot info prog bounds x) acc) (Just []) items of
                                    Just (h :: t) -> List.foldl (\x acc -> Maybe.andThen (\s -> joinSpecs s x) acc) (Just h) t |> Maybe.map ListSlot
                                    Just [] -> Just (CtorSlot "[]" [])
                                    Nothing -> Nothing
                            else Nothing
                    ECtor tag xs ->
                        if not (List.member tag [ "Just", "Ok" ]) && plainData info prog bounds expr then Just AnySlot
                        else List.foldr (\x acc -> Maybe.map2 (::) (toReturnSlot info prog bounds x) acc) (Just []) xs |> Maybe.map (CtorSlot tag)
                    ERecord fs ->
                        if plainData info prog bounds expr then Just AnySlot
                        else List.foldr (\( k, v ) acc -> Maybe.map2 (\sp rest -> ( k, sp ) :: rest) (toReturnSlot info prog bounds v) acc) (Just []) (sortedFields fs) |> Maybe.map RecordSlot
                    -- fallback-ok: Plain values summarize to AnySlot; expressions with concrete ints stay unjoined.
                    _ -> if plainData info prog bounds expr then Just AnySlot else Nothing

joinReturn : InspectInfo -> Program -> Dict String ( Int, Int ) -> SlotSpec -> Expr -> Maybe SlotSpec
joinReturn info prog bounds spec expr = toReturnSlot info prog bounds expr |> Maybe.andThen (joinSpecs spec)

intervalLimit : Int
intervalLimit = 4194303

calcExact : Num.Operation -> Int -> Int -> Maybe Int
calcExact op a b =
    case Num.calculate Num.Exact op (Num.Small a) (Num.Small b) of
        Just (Num.Small r) -> Just r
        -- fallback-ok: Exact calculation never produces Wide values.
        _ -> Nothing

evalInterval : Dict String ( Int, Int ) -> Expr -> IntervalResult
evalInterval bounds expr =
    let
        wrap a b =
            case ( a, b ) of
                ( Just lo, Just hi ) -> IntervalBounded lo hi
                -- fallback-ok: Failed exact arithmetic indicates overflow.
                _ -> IntervalOverflow
        bin f x y =
            case ( evalInterval bounds x, evalInterval bounds y ) of
                ( IntervalOverflow, _ ) -> IntervalOverflow
                ( _, IntervalOverflow ) -> IntervalOverflow
                ( IntervalBounded a1 a2, IntervalBounded b1 b2 ) -> f a1 a2 b1 b2
                -- fallback-ok: Any unknown operand yields an unknown interval.
                _ -> IntervalUnknown
    in
    case expr of
        EInt n -> if I.safe n then IntervalBounded n n else IntervalOverflow
        EWide _ -> IntervalOverflow
        EVar x ->
            case Dict.get x bounds of
                Just ( lo, hi ) -> IntervalBounded lo hi
                Nothing -> IntervalUnknown
        EPrim PAdd [ x, y ] -> bin (\a1 a2 b1 b2 -> wrap (calcExact Num.Add a1 b1) (calcExact Num.Add a2 b2)) x y
        EPrim PSub [ x, y ] -> bin (\a1 a2 b1 b2 -> wrap (calcExact Num.Subtract a1 b2) (calcExact Num.Subtract a2 b1)) x y
        EPrim PNeg [ x ] ->
            case evalInterval bounds x of
                IntervalBounded lo hi -> wrap (calcExact Num.Multiply -1 hi) (calcExact Num.Multiply -1 lo)
                other -> other
        EPrim PMul [ x, y ] ->
            bin
                (\a1 a2 b1 b2 ->
                    case
                        calcExact Num.Multiply a1 b1
                            |> Maybe.andThen
                                (\c1 ->
                                    calcExact Num.Multiply a1 b2
                                        |> Maybe.andThen
                                            (\c2 ->
                                                calcExact Num.Multiply a2 b1
                                                    |> Maybe.andThen
                                                        (\c3 ->
                                                            calcExact Num.Multiply a2 b2 |> Maybe.map (\c4 -> IntervalBounded (min4 c1 c2 c3 c4) (max4 c1 c2 c3 c4))
                                                        )
                                            )
                                )
                    of
                        Just iv -> iv
                        Nothing -> IntervalOverflow
                )
                x
                y
        EPrim PIntDiv [ x, EInt d ] ->
            if d > 0 then
                case evalInterval bounds x of
                    IntervalBounded lo hi -> IntervalBounded (lo // d) (hi // d)
                    other -> other
            else IntervalUnknown
        EPrim PModBy [ EInt d, x ] ->
            if d > 0 then
                case evalInterval bounds x of
                    IntervalOverflow -> IntervalOverflow
                    -- fallback-ok: Any non-overflowing integer mod d > 0 lies in [0, d - 1].
                    _ -> IntervalBounded 0 (d - 1)
            else IntervalUnknown
        -- fallback-ok: Other expressions have no static integer interval.
        _ -> IntervalUnknown

clampBound : String -> ( Int, Int ) -> Dict String ( Int, Int ) -> Maybe (Dict String ( Int, Int ))
clampBound v ( nLo, nHi ) bounds =
    case Dict.get v bounds of
        Nothing -> Just bounds
        Just ( lo, hi ) ->
            let ( lo2, hi2 ) = ( max lo nLo, min hi nHi ) in
            if lo2 > hi2 then Nothing else Just (Dict.insert v ( lo2, hi2 ) bounds)

refineGuard : Bool -> Dict String ( Int, Int ) -> Expr -> Maybe (Dict String ( Int, Int ))
refineGuard outcome bounds test =
    let
        varConst op v k =
            case ( outcome, op ) of
                ( True, PEq ) -> clampBound v ( k, k ) bounds
                ( False, PEq ) ->
                    case Dict.get v bounds of
                        Just ( lo, hi ) -> if k == lo then clampBound v ( lo + 1, hi ) bounds else if k == hi then clampBound v ( lo, hi - 1 ) bounds else Just bounds
                        Nothing -> Just bounds
                ( True, PLe ) -> clampBound v ( safeMin, k ) bounds
                ( False, PLe ) -> if k < safeMax then clampBound v ( k + 1, safeMax ) bounds else Nothing
                ( True, PLt ) -> if k > safeMin then clampBound v ( safeMin, k - 1 ) bounds else Nothing
                ( False, PLt ) -> clampBound v ( k, safeMax ) bounds
                ( True, PGt ) -> if k < safeMax then clampBound v ( k + 1, safeMax ) bounds else Nothing
                ( False, PGt ) -> clampBound v ( safeMin, k ) bounds
                ( True, PGe ) -> clampBound v ( k, safeMax ) bounds
                ( False, PGe ) -> if k > safeMin then clampBound v ( safeMin, k - 1 ) bounds else Nothing
                -- fallback-ok: Other operators do not constrain integer intervals.
                _ -> Just bounds
        flipOp op =
            case op of
                PLe -> PGe
                PLt -> PGt
                PGt -> PLt
                PGe -> PLe
                -- fallback-ok: Symmetric operators stay unchanged when operands are swapped.
                _ -> op
        orderPair v1 v2 =
            case ( Dict.get v1 bounds, Dict.get v2 bounds ) of
                ( Just ( lo1, _ ), Just ( _, hi2 ) ) -> clampBound v1 ( safeMin, hi2 - 1 ) bounds |> Maybe.andThen (clampBound v2 ( lo1 + 1, safeMax ))
                -- fallback-ok: Only two interval-tracked variables refine each other.
                _ -> Just bounds
    in
    if Dict.isEmpty bounds then Just bounds
    else
        case ( outcome, test ) of
            ( True, EPrim PAnd [ a, b ] ) -> refineGuard True bounds a |> Maybe.andThen (\b1 -> refineGuard True b1 b)
            ( False, EPrim POr [ a, b ] ) -> refineGuard False bounds a |> Maybe.andThen (\b1 -> refineGuard False b1 b)
            ( _, EPrim PNot [ a ] ) -> refineGuard (not outcome) bounds a
            ( _, EPrim op [ EVar v, EInt k ] ) -> varConst op v k
            ( _, EPrim op [ EInt k, EVar v ] ) -> varConst (flipOp op) v k
            ( False, EPrim PLe [ EPrim PSub [ EVar v, EInt d ], EInt k ] ) ->
                if I.safe d && I.safe k && d >= 0 then
                    if k < safeMax - d then clampBound v ( k + d + 1, safeMax ) bounds else Nothing
                else Just bounds
            ( False, EPrim PLe [ EPrim PSub [ EVar v1, EVar v2 ], EInt 0 ] ) -> orderPair v2 v1
            ( False, EPrim PGe [ EVar v1, EVar v2 ] ) -> orderPair v1 v2
            ( True, EPrim PLt [ EVar v1, EVar v2 ] ) -> orderPair v1 v2
            -- fallback-ok: Unrecognized guards leave all intervals unchanged.
            _ -> Just bounds

type alias SumCache =
    { exact : Dict String (Maybe SlotSpec), table : Dict String (List ( List SlotSpec, SlotSpec )) }

type SumResult
    = SumOk SlotSpec Bool Int Int (Set String) (Set String) (Dict String (List (List SlotSpec))) SumCache
    | SumWiden (List SlotSpec) Int Int (Set String) SumCache
    | SumNoJoin Int Int (Set String) (Set String) (Dict String (List (List SlotSpec))) SumCache
    | SumFailed

safeArithmeticRun : InspectInfo -> Program -> Expr -> Bool
safeArithmeticRun info prog expr = safeArithmeticBudget 262144 4194303 { exact = Dict.empty, table = Dict.empty } info prog expr /= Nothing

safeArithmeticBudget : Int -> Int -> SumCache -> InspectInfo -> Program -> Expr -> Maybe SumCache
safeArithmeticBudget maxFuel maxWork sums info prog expr =
    if not (withinTermBudget expr) then Nothing
    else
        case runLoop info prog False 32 maxFuel maxWork Set.empty Set.empty Dict.empty sums False Nothing False [ ( { history = Dict.empty, bounds = Dict.empty, nextId = 0, selfSum = Nothing, active = Set.empty }, expr ) ] of
            SumOk _ _ _ _ _ _ _ nextSums -> Just nextSums
            SumNoJoin _ _ _ _ _ nextSums -> Just nextSums
            -- fallback-ok: Failed or unwidened top-level runs reject the expression without updating cached summaries.
            _ -> Nothing

argPattern : Dict String ( Int, Int ) -> Expr -> SlotSpec
argPattern bounds a =
    case a of
        EVar v ->
            case Dict.get v bounds of
                Just ( lo, hi ) -> RangeSlot lo hi
                Nothing -> AnySlot
        ECtor "::" [ h, t ] ->
            if t == ECtor "[]" [] then CtorSlot "::" [ argPattern bounds h, ExactSlot (shapeKeyWith bounds t) t ]
            else ExactSlot (shapeKeyWith bounds a) a
        ECtor c xs ->
            if not (List.isEmpty xs) && c /= "::" then CtorSlot c (List.map (argPattern bounds) xs)
            else ExactSlot (shapeKeyWith bounds a) a
        ERecord fs -> RecordSlot (List.map (Tuple.mapSecond (argPattern bounds)) (sortedFields fs))
        -- fallback-ok: Other arguments match strictly by exact shape.
        _ -> ExactSlot (shapeKeyWith bounds a) a

promoteOpen : Dict String ( Int, Int ) -> SlotSpec -> SlotSpec
promoteOpen bounds sp =
    case sp of
        ExactSlot _ e -> argPattern bounds e
        RecordSlot fs -> RecordSlot (List.map (Tuple.mapSecond (promoteOpen bounds)) fs)
        CtorSlot t xs -> CtorSlot t (List.map (promoteOpen bounds) xs)
        OptSlot m xs -> OptSlot m (List.map (promoteOpen bounds) xs)
        ListSlot el -> ListSlot (promoteOpen bounds el)
        UnionSlot xs -> UnionSlot (List.map (promoteOpen bounds) xs)
        -- fallback-ok: Range, Lin and AnySlot entries keep their exact pattern.
        _ -> sp

kleenePrep : InspectInfo -> Program -> InspectState -> FuncDecl -> String -> List SlotSpec -> Maybe SlotSpec -> ( InspectState, Expr )
kleenePrep info prog baseSt fn targetKey argSpecs retSpec =
    let
        nextAct =
            case Dict.get fn.name info.peers of
                Just ps -> Set.union baseSt.active ps
                Nothing -> Set.insert fn.name baseSt.active
        ( revVals, poolBody ) =
            List.foldl
                (\sp ( vs, c ) -> let ( v, c2 ) = slotExpr sp c in ( v :: vs, c2 ))
                ( [], getPool baseSt )
                argSpecs
        wideBody = bindWide prog fn.params (List.reverse revVals) fn.body
    in
    ( { history = Dict.empty, bounds = poolBody.bounds, nextId = poolBody.nextId, selfSum = Just { key = targetKey, specs = argSpecs, ret = retSpec }, active = nextAct }, wideBody )

kleeneStep : Int -> List SlotSpec -> Maybe SlotSpec -> SumResult -> Result SumResult ( ( List SlotSpec, Maybe SlotSpec ), ( SumCache, Int, Int ), Set String )
kleeneStep roundsLeft argSpecs retSpec res =
    case res of
        SumFailed -> Err SumFailed
        SumNoJoin f2 w2 sh2 c2 l2 s2 -> Err (SumNoJoin f2 w2 sh2 c2 l2 s2)
        SumWiden nextSpecs f2 w2 sh2 s2 ->
            if roundsLeft <= 0 || nextSpecs == argSpecs then Err SumFailed
            else Ok ( ( nextSpecs, retSpec ), ( s2, f2, w2 ), sh2 )
        SumOk nextRet usedRet f2 w2 sh2 c2 l2 s2 ->
            case retSpec of
                Nothing ->
                    if not usedRet then Err (SumOk nextRet False f2 w2 sh2 c2 l2 s2)
                    else if roundsLeft <= 0 then Err SumFailed
                    else Ok ( ( argSpecs, Just nextRet ), ( s2, f2, w2 ), sh2 )
                Just prevRet ->
                    if slotSubsumes prevRet nextRet then Err (SumOk prevRet False f2 w2 sh2 c2 l2 s2)
                    else if roundsLeft <= 0 then Err SumFailed
                    else
                        case widenSlot prevRet nextRet of
                            Just wRet -> Ok ( ( argSpecs, Just wRet ), ( s2, f2, w2 ), sh2 )
                            Nothing -> Err SumFailed

kleeneLoop : InspectInfo -> Program -> InspectState -> Int -> FuncDecl -> String -> Int -> List SlotSpec -> Maybe SlotSpec -> SumCache -> Int -> Int -> Set String -> ( List SlotSpec, SumResult )
kleeneLoop info prog baseSt sumDepth fn targetKey roundsLeft argSpecs retSpec sIn fIn wIn shIn =
    let
        ( subSt, wideBody ) = kleenePrep info prog baseSt fn targetKey argSpecs retSpec
        res =
            if not (withinTermBudget wideBody) then SumFailed
            else runLoop info prog True (sumDepth - 1) fIn wIn shIn Set.empty Dict.empty sIn True retSpec False [ ( subSt, wideBody ) ]
    in
    case kleeneStep roundsLeft argSpecs retSpec res of
        Err done -> ( argSpecs, done )
        Ok ( ( nSpecs, nRet ), ( s2, f2, w2 ), sh2 ) -> kleeneLoop info prog baseSt sumDepth fn targetKey (roundsLeft - 1) nSpecs nRet s2 f2 w2 sh2

validCachedSlot : SlotSpec -> Bool
validCachedSlot sp =
    case sp of
        AnySlot -> True
        LinSlot _ -> True
        RangeSlot lo hi -> lo <= hi && inLim2 lo hi
        CtorSlot _ ss -> List.all validCachedSlot ss
        RecordSlot fs -> List.all (Tuple.second >> validCachedSlot) fs
        ListSlot el -> validCachedSlot el
        OptSlot _ ss -> List.all validCachedSlot ss
        UnionSlot ss -> List.all validCachedSlot ss
        ExactSlot _ _ -> False

callKeyOf : InspectState -> CallFrame -> String
callKeyOf st cf =
    if String.isEmpty cf.callKey then packKey cf.fnName (shapeKeys st.bounds cf.actuals)
    else cf.callKey

resolveCallBody : Program -> CallFrame -> Maybe Expr -> Maybe Expr
resolveCallBody prog cf maybeBody =
    case maybeBody of
        Just b -> Just b
        Nothing -> Dict.get cf.fnName prog.funcs |> Maybe.map (\f -> substMany (List.map2 Tuple.pair f.params cf.actuals) f.body)

lookupSummary : InspectInfo -> Program -> SumCache -> InspectState -> CallFrame -> Maybe (Maybe SlotSpec)
lookupSummary info prog summaries st cf =
    let
        fromTable =
            case Dict.get cf.fnName summaries.table of
                Nothing -> Nothing
                Just entries ->
                    let
                        find rest =
                            case rest of
                                [] -> Nothing
                                ( argSpecs, retSpec ) :: tail ->
                                    if validCachedSlot retSpec && sameLength argSpecs cf.actuals && List.all identity (List.map2 (matchesSlot info prog st.bounds) argSpecs cf.actuals) then Just (Just retSpec)
                                    else find tail
                    in
                    find entries
    in
    case fromTable of
        Just hit -> Just hit
        Nothing ->
            case Dict.get (callKeyOf st cf) summaries.exact of
                Just (Just retSpec) -> if validCachedSlot retSpec then Just (Just retSpec) else Nothing
                Just Nothing -> Just Nothing
                Nothing -> Nothing

recordSummarySpecs : InspectState -> CallFrame -> List SlotSpec -> Maybe SlotSpec -> SumCache -> SumCache
recordSummarySpecs st cf argSpecs maybeSpec sIn =
    let nextExact = Dict.insert (callKeyOf st cf) maybeSpec sIn.exact in
    case maybeSpec of
        Just retSpec ->
            let
                prev =
                    case Dict.get cf.fnName sIn.table of
                        Just xs -> List.take 11 xs
                        Nothing -> []
            in
            { exact = nextExact, table = Dict.insert cf.fnName (( argSpecs, retSpec ) :: prev) sIn.table }
        Nothing -> { sIn | exact = nextExact }

type DeferAction
    = DeferPure
    | DeferSum
    | DeferInline

deferAction : Num.Target -> Bool -> Int -> Bool -> Bool -> CallFrame -> DeferAction
deferAction target collecting sumDepth hasOuter noLenOut cf =
    if target == Num.Exact && cf.pureZero && (collecting || hasOuter) && noLenOut then DeferPure
    else if target == Num.Exact && cf.canSummarize && sumDepth > 0 && (collecting || hasOuter || cf.isRec) then DeferSum
    else DeferInline

stepCache : InspectInfo -> Program -> Bool -> InspectState -> CallFrame -> String -> String -> Set String -> Set String -> Dict String (List (List SlotSpec)) -> Maybe ( Set String, Set String, Dict String (List (List SlotSpec)) )
stepCache info prog collecting st cf key lKey shared checked learned =
    if not cf.cacheable then Just ( shared, checked, learned )
    else if Set.member key checked || (not collecting && Set.member key shared) then Nothing
    else
        let
            matchesOne specs = sameLength specs cf.actuals && List.all identity (List.map2 (matchesSlot info prog st.bounds) specs cf.actuals)
            hasLearn = not (String.isEmpty cf.learnKey)
            subsumed =
                hasLearn
                    && (case Dict.get lKey learned of
                            Just specList -> List.any matchesOne specList
                            Nothing -> False
                       )
        in
        if subsumed then Nothing
        else
            let
                nextL =
                    case ( hasLearn, cf.fixed ) of
                        ( True, Just specs ) ->
                            let
                                prev =
                                    case Dict.get lKey learned of
                                        Just xs -> List.take 7 xs
                                        Nothing -> []
                            in
                            Dict.insert lKey (specs :: prev) learned
                        -- fallback-ok: Only cacheable Fixed frames update the subsumption table.
                        _ -> learned
                nextS = if collecting then shared else Set.insert key shared
                nextC = Set.insert key checked
            in
            Just ( nextS, nextC, nextL )

runLoop : InspectInfo -> Program -> Bool -> Int -> Int -> Int -> Set String -> Set String -> Dict String (List (List SlotSpec)) -> SumCache -> Bool -> Maybe SlotSpec -> Bool -> List ( InspectState, Expr ) -> SumResult
runLoop info prog collecting sumDepth fuel work shared checked learned summaries canJoin accSpec usedRet pending =
    let
        independent e =
            case e of
                ECtor _ _ -> True
                ERecord _ -> True
                ELam _ _ -> True
                EPrim op _ -> not (arithmeticOp op) && op /= PAnd && op /= POr
                -- fallback-ok: Applications and control forms must reduce intact before separating children.
                _ -> False
        schedule st values rest = List.foldr (\v -> (::) ( st, v )) rest values
        recordSummary st cf maybeSpec sIn = recordSummarySpecs st cf (List.map (argPattern st.bounds) cf.actuals) maybeSpec sIn
    in
    case pending of
        [] ->
            if not collecting then SumOk AnySlot usedRet fuel work shared checked learned summaries
            else if canJoin then
                case accSpec of
                    Just sp -> SumOk sp usedRet fuel work shared checked learned summaries
                    Nothing -> SumNoJoin fuel work shared checked learned summaries
            else SumNoJoin fuel work shared checked learned summaries
        ( st, e ) :: rest ->
            if fuel <= 0 || work <= 0 then SumFailed
            else
                let
                    nextWork = work - 1
                    charge expr0 w =
                        let rem = budgetRemaining False expr0 in
                        if rem <= 0 then Nothing
                        else Just (w - max 1 ((65536 - rem) // 16))
                in
                if not collecting && not (exprHasFlag False info.arith e) then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet rest
                else if not collecting && independent e then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (schedule st (children e) rest)
                else
                    case stepCore (Inspect info st) prog e of
                        Advanced grew next ->
                            if not grew then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( st, next ) :: rest)
                            else
                                case charge next nextWork of
                                    Just w2 -> runLoop info prog collecting sumDepth (fuel - 1) w2 shared checked learned summaries canJoin accSpec usedRet (( st, next ) :: rest)
                                    Nothing -> SumFailed
                        IntegerStep next frames -> runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( st, plugFrames frames next ) :: rest)
                        Deferred cf nextSt maybeBody frames ->
                            let
                                step key lKey mkItem cont =
                                    case stepCache info prog collecting st cf key lKey shared checked learned of
                                        Nothing -> Just ( ( shared, checked ), learned, cont )
                                        Just ( sh2, c2, l2 ) -> Maybe.map (\item -> ( ( sh2, c2 ), l2, item :: cont )) (mkItem ())
                                hasOuter = not (List.isEmpty frames)
                                isDirectLen e0 =
                                    case e0 of
                                        EPrim PStrLen [ EVar "$" ] -> True
                                        EApp (EGlobal g) (EVar "$") -> List.member g [ "String.length", "List.length", "Set.size", "$Set.size", "Dict.size", "Array.length" ]
                                        -- fallback-ok: Only direct length inspection on the call result needs concrete preservation.
                                        _ -> False
                                noLenOut = if hasOuter then not (exprAny isDirectLen (plugFrames frames (EVar "$"))) else True
                            in
                            case deferAction prog.target collecting sumDepth hasOuter noLenOut cf of
                                DeferPure ->
                                    runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( st, plugFrames frames (EVar "$") ) :: rest)
                                DeferSum ->
                                    let applyOut v = plugFrames frames v in
                                    case lookupSummary info prog summaries st cf of
                                        Just (Just retSpec) ->
                                            let
                                                ( retVal, p2 ) = slotExpr retSpec (getPool st)
                                                resumed = applyOut retVal
                                            in
                                            if withinTermBudget resumed then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( putPool p2 st, resumed ) :: rest)
                                            else SumFailed
                                        Just Nothing ->
                                            case resolveCallBody prog cf maybeBody of
                                                Just body ->
                                                    let wrapped = applyOut body in
                                                    if withinTermBudget wrapped then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( nextSt, wrapped ) :: rest)
                                                    else SumFailed
                                                Nothing -> SumFailed
                                        Nothing ->
                                            let
                                                runSum targetCf sIn fIn wIn shIn =
                                                    if targetCf.isRec then
                                                        case Dict.get targetCf.fnName prog.funcs of
                                                            Just fn ->
                                                                let ( finalSpecs, res ) = kleeneLoop info prog st sumDepth fn targetCf.learnKey 16 (List.map (toSlot st.bounds) targetCf.actuals) Nothing sIn fIn wIn shIn in
                                                                ( Just finalSpecs, res )
                                                            Nothing -> ( Nothing, SumFailed )
                                                    else
                                                        case resolveCallBody prog targetCf maybeBody of
                                                            Just targetBody ->
                                                                if withinTermBudget targetBody then
                                                                    let
                                                                        nextAct =
                                                                            case Dict.get targetCf.fnName info.peers of
                                                                                Just ps -> Set.union st.active ps
                                                                                Nothing -> Set.insert targetCf.fnName st.active
                                                                        subSt = { history = Dict.empty, bounds = st.bounds, nextId = st.nextId, selfSum = Nothing, active = nextAct }
                                                                    in
                                                                    ( Nothing, runLoop info prog True (sumDepth - 1) fIn wIn shIn Set.empty Dict.empty sIn True Nothing False [ ( subSt, targetBody ) ] )
                                                                else ( Nothing, SumFailed )
                                                            Nothing -> ( Nothing, SumFailed )
                                                saveSpecs targetCf maybeSpecs retSpec s2 =
                                                    case maybeSpecs of
                                                        Just argSpecs -> recordSummarySpecs st targetCf (List.map (promoteOpen st.bounds) argSpecs) (Just retSpec) s2
                                                        Nothing -> recordSummary st targetCf (Just retSpec) s2
                                            in
                                            case runSum cf summaries (fuel - 1) nextWork shared of
                                                ( _, SumFailed ) -> SumFailed
                                                ( _, SumWiden _ _ _ _ _ ) -> SumFailed
                                                ( maybeSpecs, SumOk retSpec _ f2 w2 sh2 _ _ s2 ) ->
                                                    let
                                                        ( retVal, p2 ) = slotExpr retSpec (getPool st)
                                                        resumed = applyOut retVal
                                                    in
                                                    if withinTermBudget resumed then runLoop info prog collecting sumDepth f2 w2 sh2 checked learned (saveSpecs cf maybeSpecs retSpec s2) canJoin accSpec usedRet (( putPool p2 st, resumed ) :: rest)
                                                    else SumFailed
                                                ( _, SumNoJoin f2 w2 sh2 _ _ s2 ) ->
                                                    case resolveCallBody prog cf maybeBody of
                                                        Just body ->
                                                            let wrapped = applyOut body in
                                                            if withinTermBudget wrapped then runLoop info prog collecting sumDepth f2 w2 sh2 checked learned (recordSummary st cf Nothing s2) canJoin accSpec usedRet (( nextSt, wrapped ) :: rest)
                                                            else SumFailed
                                                        Nothing -> SumFailed
                                DeferInline ->
                                    let ck = callKeyOf st cf in
                                    if not hasOuter then
                                        let
                                            key = if cf.inMutual then packKey "$S" [ ck, historySig nextSt.bounds (Dict.remove cf.learnKey nextSt.history) ] else ck
                                            lKey = if cf.inMutual then "" else cf.learnKey
                                            mkNext () = resolveCallBody prog cf maybeBody |> Maybe.andThen (\b -> if withinTermBudget b then Just ( nextSt, b ) else Nothing)
                                        in
                                        case step key lKey mkNext rest of
                                            Just ( ( sh2, c2 ), l2, p2 ) -> runLoop info prog collecting sumDepth (fuel - 1) nextWork sh2 c2 l2 summaries canJoin accSpec usedRet p2
                                            Nothing -> SumFailed
                                    else
                                        let wrapped = plugFrames frames (EVar "$") in
                                        if not (withinTermBudget wrapped) then SumFailed
                                        else if cf.cacheable then
                                            let
                                                wk = shapeKeyWith st.bounds wrapped
                                                hKey =
                                                    if Dict.isEmpty nextSt.history || (not cf.inMutual && Set.isEmpty (Set.intersect (globals wrapped) info.hasRec)) then ""
                                                    else historySig nextSt.bounds (Dict.remove cf.learnKey nextSt.history)
                                                mkNext () =
                                                    resolveCallBody prog cf maybeBody
                                                        |> Maybe.andThen (\b -> let nextE = plugFrames frames b in if withinTermBudget nextE then Just ( nextSt, nextE ) else Nothing)
                                            in
                                            case step (packKey "$W" [ ck, wk, hKey ]) (packKey "$L" [ cf.learnKey, wk, hKey ]) mkNext rest of
                                                Just ( ( sh2, c2 ), l2, p2 ) -> runLoop info prog collecting sumDepth (fuel - 1) nextWork sh2 c2 l2 summaries canJoin accSpec usedRet p2
                                                Nothing -> SumFailed
                                        else
                                            case resolveCallBody prog cf maybeBody of
                                                Just b ->
                                                    let nextE = plugFrames frames b in
                                                    if withinTermBudget nextE then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( nextSt, nextE ) :: rest)
                                                    else SumFailed
                                                Nothing -> SumFailed
                        SelfHit retStep frames ->
                            case retStep of
                                Nothing -> runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec (usedRet || not (List.isEmpty frames)) rest
                                Just ( st2, v ) ->
                                    let nextE = plugFrames frames v in
                                    if withinTermBudget nextE then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (( st2, nextE ) :: rest)
                                    else SumFailed
                        Alternatives grew tests branches frames ->
                            let
                                pluggedBranches = List.map (\( bst, b ) -> ( bst, plugFrames frames b )) branches
                                okBranches = not (grew || not (List.isEmpty frames)) || List.all (\( _, b ) -> withinTermBudget b) pluggedBranches
                                nextPending = pluggedBranches ++ rest
                                arithTests = List.filter (exprHasFlag False info.arith) tests
                            in
                            if not okBranches then SumFailed
                            else if not collecting then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet (schedule st arithTests nextPending)
                            else if List.isEmpty arithTests then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet nextPending
                            else
                                case runLoop info prog False sumDepth (fuel - 1) nextWork shared shared Dict.empty summaries False Nothing False (schedule st arithTests []) of
                                    SumFailed -> SumFailed
                                    SumWiden nextSpecs f2 w2 sh2 s2 -> SumWiden nextSpecs f2 w2 sh2 s2
                                    SumOk _ _ f2 w2 sh2 _ _ s2 -> runLoop info prog collecting sumDepth f2 w2 sh2 checked learned s2 canJoin accSpec usedRet nextPending
                                    SumNoJoin f2 w2 sh2 _ _ s2 -> runLoop info prog collecting sumDepth f2 w2 sh2 checked learned s2 canJoin accSpec usedRet nextPending
                        WidenSelf nextSpecs -> SumWiden nextSpecs (fuel - 1) nextWork shared summaries
                        Unbounded -> SumFailed
                        Inspected ->
                            if not collecting then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries canJoin accSpec usedRet rest
                            else if not canJoin then runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries False Nothing usedRet rest
                            else
                                let
                                    nextAcc =
                                        case accSpec of
                                            Nothing -> toReturnSlot info prog st.bounds e
                                            Just sp -> joinReturn info prog st.bounds sp e
                                in
                                case nextAcc of
                                    Just sp -> runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries True (Just sp) usedRet rest
                                    Nothing -> runLoop info prog collecting sumDepth (fuel - 1) nextWork shared checked learned summaries False Nothing usedRet rest
                        Blocked -> SumFailed

arithmeticOp : PrimOp -> Bool
arithmeticOp op = List.member op [ PAdd, PSub, PMul, PNeg ]

isIntLiteral : Expr -> Bool
isIntLiteral = integer >> (/=) Nothing

shapeKeyWith : Dict String ( Int, Int ) -> Expr -> String
shapeKeyWith bounds = exprKey (ShapeKey bounds) Dict.empty 0

callbackArity : String -> Maybe Int
callbackArity fn =
    let
        name =
            if String.startsWith "$" fn then String.dropLeft 1 fn
            else fn
    in
    if List.member name [ "Tuple.mapFirst", "Tuple.mapSecond", "List.map", "Set.filter", "Array.map", "List.filter", "List.all", "List.any", "List.filterMap", "List.concatMap", "Maybe.map", "Maybe.andThen", "Result.map", "Result.mapError", "Result.andThen" ] then Just 1
    else if List.member name [ "List.foldl", "List.foldr", "List.map2", "List.indexedMap", "List.indexedMapFrom", "Maybe.map2", "Result.map2", "Set.foldl", "Dict.map", "Dict.filter" ] then Just 2
    else if List.member name [ "Maybe.map3", "Dict.foldl" ] then Just 3
    else Nothing

totalCallback : Program -> Int -> Expr -> Bool
totalCallback prog arity expr =
    case expr of
        ELam _ body ->
            if arity == 1 then isTotalExpr prog body
            else totalCallback prog (arity - 1) body

        -- fallback-ok: Try a named partial application after peeling lambdas.
        _ ->
            case unrollApp expr of
                ( EGlobal name, supplied ) ->
                    case Dict.get name prog.funcs of
                        Just f ->
                            (f.isTotal || onDomain name supplied)
                                && List.length supplied
                                + arity
                                == List.length f.params
                                && callbackArity name
                                == Nothing
                                && List.all (isTotalExpr prog) supplied

                        -- fallback-ok: An unresolved callback has no totality proof.
                        _ -> False

                -- fallback-ok: A computed function has no known callback contract.
                _ -> False

{-| Collect free variables in an expression.
-}
type References
    = Lexical
    | Global
    | Eager

freeVars : Expr -> Set String
freeVars = references Lexical

globals : Expr -> Set String
globals = references Global

{-| Only lexical names can be bound. A lambda delays its references for
initialization, but never hides a global edge from the termination check.
-}
references : References -> Expr -> Set String
references kind expr =
    let
        go = references kind
        many = List.foldl (go >> Set.union)
        under names body =
            if kind == Lexical then Set.diff (go body) names
            else go body
    in
    case expr of
        EVar x ->
            if kind == Lexical then Set.singleton x
            else Set.empty
        EGlobal name ->
            if kind == Lexical then Set.empty
            else Set.singleton name
        ELam x body ->
            if kind == Eager then Set.empty
            else under (Set.singleton x) body
        ELet x _ rhs body -> Set.union (go rhs) (under (Set.singleton x) body)
        ECase scrut arms -> List.foldl (\( pat, body ) acc -> Set.union acc (under (patternVars pat) body)) (go scrut) arms

        -- fallback-ok: Other nodes introduce no bindings or direct references.
        _ -> many Set.empty (children expr)

patternVars : Pattern -> Set String
patternVars pat =
    case pat of
        PWild -> Set.empty
        PVar x -> Set.singleton x
        PRecord names -> Set.fromList (List.map Tuple.second names)
        PInt _ -> Set.empty
        PBool _ -> Set.empty
        PString _ -> Set.empty
        PChar _ -> Set.empty
        PUnit -> Set.empty
        PCtor _ pats -> List.foldl (\p acc -> Set.union (patternVars p) acc) Set.empty pats
        PAs inner x -> Set.insert x (patternVars inner)

freshName : Set String -> String -> String
freshName avoid base =
    if Set.member base avoid then freshName avoid (base ++ "_")
    else base

{-| Capture-avoiding substitution `subst target replacement expr`,
implemented as single-pass simultaneous `substEnv` so it is both fast and
strictly structurally recursive on `expr`.
-}
subst : String -> Expr -> Expr -> Expr
subst target replacement expr = substEnv (Dict.singleton target replacement) expr

substEnv : Dict String Expr -> Expr -> Expr
substEnv env expr =
    if Dict.isEmpty env then expr
    else
        case expr of
            EVar x ->
                -- fallback-ok: An unbound variable survives simultaneous substitution.
                Dict.get x env |> Maybe.withDefault expr
            EInt _ -> expr
            EWide _ -> expr
            EBool _ -> expr
            EString _ -> expr
            EChar _ -> expr
            EUnit -> expr
            EGlobal _ -> expr
            -- fallback-ok: Compound expressions compute free variables of the substitution once.
            _ -> substEnvFree (Dict.values env |> List.foldl (\v acc -> Set.union (freeVars v) acc) Set.empty) env expr

substEnvFree : Set String -> Dict String Expr -> Expr -> Expr
substEnvFree topFree env expr =
    let
        freeIn d = Dict.values d |> List.foldl (\v acc -> Set.union (freeVars v) acc) Set.empty
        substBinder x body =
            let envWithout = Dict.remove x env in
            if Dict.isEmpty envWithout then ( x, body )
            else if not (Set.member x topFree) then ( x, substEnvFree topFree envWithout body )
            else
                let envFree = freeIn envWithout in
                if Set.member x envFree then
                    let fresh = freshName (Set.union envFree (freeVars body) |> Set.insert x) x in
                    ( fresh, substEnvFree (Set.insert fresh envFree) (Dict.insert x (EVar fresh) envWithout) body )
                else ( x, substEnvFree envFree envWithout body )
        substArm ( pat, body ) =
            let
                bound = patternVars pat
                envWithout = Set.foldl Dict.remove env bound
            in
            if Dict.isEmpty envWithout then ( pat, body )
            else if Set.isEmpty (Set.intersect bound topFree) then ( pat, substEnvFree topFree envWithout body )
            else
                let
                    envFree = freeIn envWithout
                    conflicts = Set.intersect bound envFree
                in
                if Set.isEmpty conflicts then ( pat, substEnvFree envFree envWithout body )
                else
                    let
                        avoid = Set.union envFree (Set.union (freeVars body) bound)
                        ( pat2, env2, av2 ) =
                            Set.foldl (\old ( pAcc, eAcc, av ) -> let fresh = freshName av old in ( renamePattern old fresh pAcc, Dict.insert old (EVar fresh) eAcc, Set.insert fresh av )) ( pat, envWithout, avoid ) conflicts
                    in
                    ( pat2, substEnvFree av2 env2 body )
    in
    case expr of
        EVar x ->
            -- fallback-ok: An unbound variable survives simultaneous substitution.
            Dict.get x env |> Maybe.withDefault expr
        ECtor "::" [ _, _ ] -> let ( items, tail ) = listSpine expr in listFrom (List.map (substEnvFree topFree env) items) (substEnvFree topFree env tail)
        ECtor c args -> ECtor c (List.map (substEnvFree topFree env) args)
        ERecord fields -> ERecord (List.map (\( k, v ) -> ( k, substEnvFree topFree env v )) fields)
        EAccess rec field -> EAccess (substEnvFree topFree env rec) field
        EUpdate rec fields -> EUpdate (substEnvFree topFree env rec) (List.map (\( k, v ) -> ( k, substEnvFree topFree env v )) fields)
        ELam x body -> let ( x2, b2 ) = substBinder x body in ELam x2 b2
        EApp f a -> EApp (substEnvFree topFree env f) (substEnvFree topFree env a)
        ELet x signature rhs body -> let ( x2, b2 ) = substBinder x body in ELet x2 signature (substEnvFree topFree env rhs) b2
        EIf c t f -> EIf (substEnvFree topFree env c) (substEnvFree topFree env t) (substEnvFree topFree env f)
        ECase scrut arms -> ECase (substEnvFree topFree env scrut) (List.map substArm arms)
        EPrim op args -> EPrim op (List.map (substEnvFree topFree env) args)
        -- fallback-ok: Globals and atomic literals contain no bound variables.
        _ -> expr

renamePattern : String -> String -> Pattern -> Pattern
renamePattern old new pat =
    case pat of
        PWild -> PWild
        PVar x -> if x == old then PVar new else pat
        PCtor c pats -> PCtor c (List.map (renamePattern old new) pats)
        PRecord fields -> PRecord (List.map (\( field, name ) -> ( field, if name == old then new else name )) fields)
        PAs inner x -> PAs (renamePattern old new inner) (if x == old then new else x)
        -- fallback-ok: Patterns without the renamed binder stay unchanged.
        _ -> pat

type Match
    = Mismatch
    | Matched Bool (List ( String, Expr ))

{-| A symbolic test blocks selection without losing other bindings in
the same pattern. Only a definite match permits deterministic reduction.
-}
inspectPattern : Pattern -> Expr -> Match
inspectPattern pat val =
    let
        literal equal =
            if equal then Matched True []
            else Mismatch
        combine item rest =
            case ( item, rest ) of
                ( Matched a xs, Matched b ys ) -> Matched (a && b) (xs ++ ys)

                -- fallback-ok: Either mismatch rules out the entire pattern.
                _ -> Mismatch
    in
    case ( pat, val ) of
        ( PWild, _ ) -> Matched True []
        ( PVar x, _ ) -> Matched True [ ( x, val ) ]
        ( PRecord fields, _ ) -> Matched True (List.map (\( field, name ) -> ( name, EAccess val field )) fields)
        ( PAs inner x, _ ) -> combine (Matched True [ ( x, val ) ]) (inspectPattern inner val)
        ( PInt a, EInt b ) -> literal (a == b)
        ( PInt _, EWide _ ) -> Mismatch
        ( PBool a, EBool b ) -> literal (a == b)
        ( PString a, EString b ) -> literal (a == b)
        ( PChar a, EChar b ) -> literal (a == b)
        ( PUnit, EUnit ) -> Matched True []
        ( PCtor c1 pats, ECtor c2 args ) ->
            if c1 == c2 && List.length pats == List.length args then List.map2 inspectPattern pats args |> List.foldr combine (Matched True [])
            else Mismatch

        -- fallback-ok: An unknown head cannot decide a literal or constructor.
        _ -> Matched False []

matchPattern : Pattern -> Expr -> Maybe (List ( String, Expr ))
matchPattern pat val =
    case inspectPattern pat val of
        Matched True bindings -> Just bindings

        -- fallback-ok: Only a definite match may pick a branch.
        _ -> Nothing

{-| True if two values have definitely distinct constructors or literal values.
-}
headsDistinct : Expr -> Expr -> Bool
headsDistinct a b =
    case ( a, b ) of
        ( EInt x, EInt y ) -> x /= y
        ( EWide _, _ ) -> isIntLiteral b && a /= b
        ( EInt _, EWide _ ) -> True
        ( EBool x, EBool y ) -> x /= y
        ( EString x, EString y ) -> x /= y
        ( EChar x, EChar y ) -> x /= y
        ( ECtor c1 _, ECtor c2 _ ) -> c1 /= c2

        -- fallback-ok: Only provably distinct heads justify a contradiction.
        _ -> False

{-| One small-step CBV reduction allowing ANY function in `prog.funcs` to unfold
(used for relational `Evaluates`, where diverging functions never reach a value).
-}
stepRaw : Program -> Expr -> Maybe Expr
stepRaw prog expr = Maybe.map .value (rawReduction prog expr)

{-| One small-step CBV reduction unfolding ONLY total functions (`isTotal == True`).
Sound for propositional equality (`FEq`) and `Check.reduce`.
-}
stepTotal : Program -> Expr -> Maybe Expr
stepTotal prog expr = Maybe.map .value (totalReduction prog expr)

{-| A native step can require Int even when it wraps to a small literal.
-}
type alias Reduction =
    { value : Expr, integerContext : Maybe (Expr -> Expr) }

rawReduction : Program -> Expr -> Maybe Reduction
rawReduction prog expr = single (stepCore Raw prog expr)

totalReduction : Program -> Expr -> Maybe Reduction
totalReduction prog expr = single (stepCore Total prog expr)

{-| Lift symbolic splits through the same frames as deterministic steps.
Only inspection requests alternatives, sharing one frame across all arms.
-}
type alias CallFrame =
    { fnName : String, cacheable : Bool, inMutual : Bool, isRec : Bool, canSummarize : Bool, pureZero : Bool, isPrelude : Bool, callKey : String, learnKey : String, actuals : List Expr, fixed : Maybe (List SlotSpec) }

type StepFrame
    = FListItem (List Expr) (List Expr) Expr | FListTail (List Expr) | FCtor String (List Expr) (List Expr)
    | FRecord (List ( String, Expr )) String (List ( String, Expr )) | FAccess String | FUpdateBase (List ( String, Expr ))
    | FUpdateField Expr (List ( String, Expr )) String (List ( String, Expr )) | FLet String (Maybe Sort) Expr | FIf Expr Expr
    | FCase (List ( Pattern, Expr )) | FPrim PrimOp (List Expr) (List Expr) | FAnd Expr | FOr Expr | FAppFn Expr | FAppArg Expr

plugFrame : StepFrame -> Expr -> Expr
plugFrame frame hole =
    case frame of
        FListItem rev tail end -> listFrom (List.reverse rev ++ (hole :: tail)) end
        FListTail items -> listFrom items hole
        FCtor c rev tail -> ECtor c (List.reverse rev ++ (hole :: tail))
        FRecord rev k tail -> ERecord (List.reverse rev ++ (( k, hole ) :: tail))
        FAccess field -> EAccess hole field
        FUpdateBase updates -> EUpdate hole updates
        FUpdateField rec rev k tail -> EUpdate rec (List.reverse rev ++ (( k, hole ) :: tail))
        FLet x sig body -> ELet x sig hole body
        FIf yes no -> EIf hole yes no
        FCase arms -> ECase hole arms
        FPrim op rev tail -> EPrim op (List.reverse rev ++ (hole :: tail))
        FAnd b -> EPrim PAnd [ hole, b ]
        FOr b -> EPrim POr [ hole, b ]
        FAppFn arg -> EApp hole arg
        FAppArg fn -> EApp fn hole

plugFrames : List StepFrame -> Expr -> Expr
plugFrames frames expr = List.foldr plugFrame expr frames

type Progress
    = Advanced Bool Expr
    | IntegerStep Expr (List StepFrame)
    | Deferred CallFrame InspectState (Maybe Expr) (List StepFrame)
    | SelfHit (Maybe ( InspectState, Expr )) (List StepFrame)
    | WidenSelf (List SlotSpec)
    | Unbounded
    | Inspected
    | Blocked
    | Alternatives Bool (List Expr) (List ( InspectState, Expr )) (List StepFrame)

inContext : StepFrame -> Progress -> Progress
inContext frame progress =
    case progress of
        Advanced grew value -> Advanced grew (plugFrame frame value)
        IntegerStep value frames -> IntegerStep value (frame :: frames)
        Deferred cf st value frames -> Deferred cf st value (frame :: frames)
        SelfHit ret frames -> SelfHit ret (frame :: frames)
        Alternatives grew conditions branches frames -> Alternatives grew conditions branches (frame :: frames)
        -- fallback-ok: An obligation without a next expression propagates unchanged.
        _ -> progress

single : Progress -> Maybe Reduction
single progress =
    case progress of
        Advanced _ next -> Just (Reduction next Nothing)
        IntegerStep next frames -> Just (Reduction (plugFrames frames next) (Just (plugFrames frames)))
        -- fallback-ok: A blocked or symbolic transition is never a proof step.
        _ -> Nothing

type Evaluation
    = Raw
    | Total
    | Inspect InspectInfo InspectState

residual : Evaluation -> Progress
residual mode =
    case mode of
        Inspect _ _ -> Inspected
        -- fallback-ok: Execution has no deterministic step.
        _ -> Blocked

operand : Evaluation -> Program -> Expr -> Maybe Progress
operand mode prog term =
    case stepCore mode prog term of
        Inspected -> Nothing
        Blocked -> if isValue prog term || (mode == Total && isTotalExpr prog term) then Nothing else Just Blocked
        progress -> Just progress

strict : Evaluation -> Program -> Expr -> StepFrame -> (() -> Progress) -> Progress
strict mode prog term frame finish =
    case operand mode prog term of
        Nothing -> finish ()
        Just progress -> inContext frame progress

conditional : Evaluation -> Program -> Expr -> Expr -> Expr -> StepFrame -> Progress
conditional mode prog test yes no frame =
    let
        split st cond =
            let
                branch outcome body =
                    case refineGuard outcome st.bounds cond of
                        Just b -> [ ( { st | bounds = b }, body ) ]
                        Nothing -> []
            in
            branch True yes ++ branch False no
    in
    case test of
        EBool True -> Advanced False yes
        EBool False -> Advanced False no
        -- fallback-ok: The test must reduce before a branch can be selected.
        _ ->
            case mode of
                Inspect info st ->
                    if Dict.isEmpty st.bounds && not (Set.isEmpty (freeVars test)) && scanTerm info.arith test == Clean then
                        Alternatives False [] [ ( st, yes ), ( st, no ) ] []
                    else
                        case stepCore mode prog test of
                            Inspected -> Alternatives False [ test ] (split st test) []
                            Deferred _ _ _ _ -> Alternatives False [ test ] (split st test) []
                            Alternatives grew innerTests innerOutcomes innerFrames ->
                                let
                                    results = List.map (\( _, o ) -> plugFrames innerFrames o) innerOutcomes
                                    mapBranch ( bst, o ) =
                                        case plugFrames innerFrames o of
                                            EBool True -> [ ( bst, yes ) ]
                                            EBool False -> [ ( bst, no ) ]
                                            cond -> split bst cond
                                in
                                Alternatives grew (innerTests ++ results) (List.concatMap mapBranch innerOutcomes) []
                            progress -> inContext frame progress
                -- fallback-ok: Non-inspect modes evaluate conditions deterministically.
                _ -> inContext frame (stepCore mode prog test)

advanceArgs : Evaluation -> Program -> (List Expr -> List Expr -> StepFrame) -> (() -> Progress) -> List Expr -> Progress
advanceArgs mode prog mkFrame finish items =
    let
        walk rev rest =
            case rest of
                [] -> Nothing
                item :: tail ->
                    case operand mode prog item of
                        Nothing -> walk (item :: rev) tail
                        Just progress -> Just (inContext (mkFrame rev tail) progress)
    in
    case walk [] items of
        Just progress -> progress
        Nothing -> finish ()

advanceFields : Evaluation -> Program -> (List ( String, Expr ) -> String -> List ( String, Expr ) -> StepFrame) -> (() -> Progress) -> List ( String, Expr ) -> Progress
advanceFields mode prog mkFrame finish items =
    let
        walk rev rest =
            case rest of
                [] -> Nothing
                ( k, v ) :: tail ->
                    case operand mode prog v of
                        Nothing -> walk (( k, v ) :: rev) tail
                        Just progress -> Just (inContext (mkFrame rev k tail) progress)
    in
    case walk [] items of
        Just progress -> progress
        Nothing -> finish ()

stepCore : Evaluation -> Program -> Expr -> Progress
stepCore mode prog expr =
    case expr of
        EGlobal name ->
            case Dict.get name prog.funcs of
                Just f ->
                    if List.isEmpty f.params && (mode /= Total || f.isTotal) then
                        case mode of
                            Inspect info _ ->
                                if prog.target == Num.Exact && Set.member name info.firstOrder && not (Set.member name info.arith) && not (Set.member name info.concrete) then Advanced False (EVar "$")
                                else Advanced True f.body
                            -- fallback-ok: Raw and Total always unfold zero-argument constants.
                            _ -> Advanced True f.body
                    else residual mode
                Nothing -> residual mode
        ECtor "::" [ _, _ ] ->
            let ( items, tail ) = listSpine expr in advanceArgs mode prog (\rev rest -> FListItem rev rest tail) (\_ -> inContext (FListTail items) (stepCore mode prog tail)) items
        ECtor c items -> advanceArgs mode prog (FCtor c) (\_ -> residual mode) items
        ERecord items ->
            let
                finish () =
                    if mode == Total then
                        let sorted = List.sortBy Tuple.first items in
                        if sorted == items then Blocked else Advanced False (ERecord sorted)
                    else residual mode
            in
            advanceFields mode prog FRecord finish items
        EAccess rec field ->
            let
                finish () =
                    case rec of
                        ERecord items ->
                            case lookupField field items of
                                Just chosen -> Advanced False chosen
                                Nothing -> Blocked
                        EUpdate base updates ->
                            case mode of
                                Inspect _ _ ->
                                    case lookupField field updates of
                                        Just chosen -> Advanced False chosen
                                        Nothing -> Advanced False (EAccess base field)
                                -- fallback-ok: Raw and Total require concrete records for field projection.
                                _ -> residual mode
                        -- fallback-ok: The inspected base has no concrete field to select.
                        _ -> residual mode
            in
            strict mode prog rec (FAccess field) finish
        EUpdate rec updates ->
            let
                finish () =
                    case rec of
                        ERecord orig -> Advanced False (ERecord (applyRecordUpdates orig updates))
                        -- fallback-ok: The base and all field computations are accounted for.
                        _ -> residual mode
            in
            strict mode prog rec (FUpdateBase updates) (\_ -> advanceFields mode prog (FUpdateField rec) finish updates)
        ELet x signature rhs body -> strict mode prog rhs (FLet x signature body) (\_ -> bindStep mode prog x rhs body)
        EIf test yes no -> conditional mode prog test yes no (FIf yes no)
        ECase scrut arms -> strict mode prog scrut (FCase arms) (\_ -> matchArms mode scrut arms)
        EPrim PAnd [ a, b ] -> conditional mode prog a b (EBool False) (FAnd b)
        EPrim POr [ a, b ] -> conditional mode prog a (EBool True) b (FOr b)
        EPrim op items ->
            let
                negativeZeroStep =
                    case operation op items of
                        Just ( kind, x, y ) ->
                            case ( integer x, integer y ) of
                                ( Just a, Just b ) -> Num.producesNegativeZero kind a b

                                -- fallback-ok: Non-integer operands cannot produce concrete -0.
                                _ -> False
                        Nothing -> False
                finish () =
                    case evalPrim prog.target op items of
                        Just result ->
                            if arithmeticOp op && (negativeZeroStep || (prog.target /= Num.Exact && evalPrim Num.Exact op items /= Just result)) then IntegerStep result []
                            else Advanced False result
                        Nothing ->
                            case ( mode, op, items ) of
                                ( Inspect _ _, PIntDiv, [ _, EInt 0 ] ) -> Advanced False (EInt 0)
                                ( Inspect info st, PIntDiv, [ x, EInt d ] ) ->
                                    if not (Num.exactRequired prog.target) && d > 0 && isSafeInt d && not (isIntLiteral x) then
                                        case evalInterval st.bounds x of
                                            IntervalBounded lo hi ->
                                                let v = "$r" ++ String.fromInt st.nextId in Alternatives False [] [ ( { st | bounds = Dict.insert v ( lo // d, hi // d ) st.bounds, nextId = st.nextId + 1 }, EVar v ) ] []
                                            IntervalUnknown ->
                                                if not (Set.isEmpty (freeVars x)) && not (exprHasFlag True info.concrete x) then Advanced False (EVar "$") else residual mode
                                            IntervalOverflow -> Unbounded
                                    else residual mode
                                ( Inspect _ st, PModBy, [ EInt d, x ] ) ->
                                    if not (Num.exactRequired prog.target) && d > 0 && isSafeInt d && not (isIntLiteral x) && evalInterval st.bounds x /= IntervalOverflow then
                                        let v = "$r" ++ String.fromInt st.nextId in Alternatives False [] [ ( { st | bounds = Dict.insert v ( 0, d - 1 ) st.bounds, nextId = st.nextId + 1 }, EVar v ) ] []
                                    else residual mode
                                ( Inspect _ st, _, _ ) ->
                                    if arithmeticOp op && (List.all isIntLiteral items || evalInterval st.bounds expr == IntervalOverflow || (Num.exactRequired prog.target && magnitudeBound prog.target expr == Nothing)) then Unbounded
                                    else residual mode
                                -- fallback-ok: Raw and Total leave symbolic primitive applications stuck.
                                _ -> residual mode
            in
            advanceArgs mode prog (FPrim op) finish items
        EApp fn arg ->
            let
                apply () =
                    case fn of
                        ELam x body -> bindStep mode prog x arg body

                        -- fallback-ok: After beta reduction, only a named function may unfold.
                        _ -> unfold mode prog expr
            in
            strict mode prog fn (FAppFn arg) (\_ -> strict mode prog arg (FAppArg fn) apply)

        -- fallback-ok: Variables, literals and lambdas have no reduction.
        _ -> residual mode

substGuarded : String -> Expr -> Expr -> Maybe Expr
substGuarded x value body =
    let
        countFree e acc =
            if acc > 65536 then acc
            else
                case e of
                    EVar v -> if v == x then acc + 1 else acc
                    ELam p b -> if p == x then acc else countFree b acc
                    ELet p _ rhs b -> countFree rhs (if p == x then acc else countFree b acc)
                    ECase scrut arms -> List.foldl (\( pat, b ) a -> if Set.member x (patternVars pat) then a else countFree b a) (countFree scrut acc) arms
                    -- fallback-ok: Other expression forms introduce no local binders.
                    _ -> List.foldl countFree acc (children e)
        rv = budgetRemaining False value
        rb = budgetRemaining False body
    in
    if rv > 0 && rb > 0 then
        let occ = countFree body 0 in
        if occ == 0 || (65536 - rb) + occ * (65536 - rv) <= 65536 then Just (subst x value body) else Nothing
    else Nothing

bindStep : Evaluation -> Program -> String -> Expr -> Expr -> Progress
bindStep mode prog x value body =
    let
        direct () =
            case bindArg mode prog value x body of
                EVar v -> Advanced False (subst x (EVar v) body)
                EInt n -> Advanced False (subst x (EInt n) body)
                EBool b -> Advanced False (subst x (EBool b) body)
                arg ->
                    case substGuarded x arg body of
                        Just next -> Advanced True next
                        Nothing -> Unbounded
    in
    case mode of
        Inspect _ st ->
            case value of
                EPrim _ _ ->
                    case evalInterval st.bounds value of
                        IntervalBounded lo hi ->
                            if lo < hi && inLim2 lo hi then
                                let ( _, v, p2 ) = allocRange lo hi (getPool st) in
                                Alternatives False [] [ ( putPool p2 st, subst x v body ) ] []
                            else direct ()
                        -- fallback-ok: Non-interval primitive bindings fall through to normal guarded substitution.
                        _ -> direct ()
                -- fallback-ok: Non-primitive bindings use normal guarded substitution.
                _ -> direct ()
        -- fallback-ok: Exact Raw and Total steps always perform direct substitution.
        _ -> Advanced True (subst x value body)

bindArg : Evaluation -> Program -> Expr -> String -> Expr -> Expr
bindArg mode prog value hint body =
    case mode of
        Inspect info st ->
            let
                tracked =
                    case evalInterval st.bounds value of
                        IntervalBounded _ _ -> True
                        -- fallback-ok: Only bounded interval expressions must be preserved through binding.
                        _ -> False
            in
            if Num.exactRequired prog.target || concreteShape prog value || Set.isEmpty (freeVars value) || exprHasFlag True info.concrete value || hasArithCallable info prog value || tracked then value
            else EVar (freshName (freeVars body) ("$" ++ hint))
        -- fallback-ok: Exact execution always substitutes the real expression.
        _ -> value

concreteShape : Program -> Expr -> Bool
concreteShape prog expr =
    case expr of
        ECtor _ _ -> True
        ERecord _ -> True
        -- fallback-ok: Only values, constructors and records carry concrete structure.
        _ -> isValue prog expr

scalarBuiltin : String -> Bool
scalarBuiltin name =
    List.member name [ "Basics.compare", "String.isEmpty", "String.fromInt", "String.fromChar", "String.join", "String.concat", "String.contains", "String.dropLeft", "String.startsWith", "Char.fromCode" ]

unfold : Evaluation -> Program -> Expr -> Progress
unfold mode prog expr =
    let ( head, args ) = unrollApp expr in
    case head of
        EGlobal name ->
            case Dict.get name prog.funcs of
                Just f ->
                    if List.length args /= List.length f.params then residual mode
                    else
                        case mode of
                            Raw -> Advanced True (substMany (List.map2 Tuple.pair f.params args) f.body)
                            Total ->
                                if f.isTotal || onDomain name args then
                                    let
                                        body = substMany (List.map2 Tuple.pair f.params args) f.body
                                        stuck =
                                            case body of
                                                ECase scrut arms -> isValue prog scrut && Maybe.map .value (single (matchArms Raw scrut arms)) == Nothing
                                                -- fallback-ok: Non-case bodies do not suspend structural recursion.
                                                _ -> False
                                    in
                                    if stuck && Set.member name (globals f.body) then Blocked else Advanced True body
                                else Blocked
                            Inspect info st ->
                                case unfoldInspect info st prog name f expr args of
                                    UAdvance e1 -> Advanced True e1
                                    UDefer cf nextSt b1 -> Deferred cf nextSt b1 []
                                    USelf ret -> SelfHit ret []
                                    UWiden ss -> WidenSelf ss
                                    UUnbounded -> Unbounded
                                    UBlocked -> Blocked
                Nothing ->
                    case mode of
                        Inspect info st ->
                            if name == "Debug.todo" then Unbounded
                            else if name == "Char.toCode" then
                                case args of
                                    [ EChar c ] -> Advanced False (EInt (Char.toCode c))
                                    [ _ ] ->
                                        if List.any (hasArithCallable info prog) args then Unbounded
                                        else
                                            let v = "$r" ++ String.fromInt st.nextId in Alternatives False [] [ ( { st | bounds = Dict.insert v ( 0, 1114111 ) st.bounds, nextId = st.nextId + 1 }, EVar v ) ] []
                                    -- fallback-ok: Under- or over-applied Char.toCode stays unreduced.
                                    _ -> Inspected
                            else if name == "String.all" then
                                case args of
                                    [ p, _ ] -> Advanced True (EApp (EApp (EGlobal "List.all") p) (EVar "$"))
                                    -- fallback-ok: Under- or over-applied String.all stays unreduced.
                                    _ -> Inspected
                            else if scalarBuiltin name then if List.any (hasArithCallable info prog) args then Unbounded else Advanced False (EVar "$")
                            else if List.any (exprHasFlag False info.arith) args || List.any (exprHasFlag True info.concrete) args then Unbounded
                            else Inspected
                        -- fallback-ok: Raw and Total cannot reduce unmodeled builtins.
                        _ -> residual mode
        EVar _ ->
            case mode of
                Inspect info _ -> if List.any (hasArithCallable info prog) args then Unbounded else Inspected
                -- fallback-ok: Raw and Total cannot reduce open function applications.
                _ -> residual mode
        -- fallback-ok: An unknown application head cannot reduce.
        _ -> residual mode

isCallableNode : Program -> Expr -> Bool
isCallableNode prog node =
    case node of
        ELam _ _ -> True
        EGlobal g -> Maybe.map (\fn -> not (List.isEmpty fn.params)) (Dict.get g prog.funcs) == Just True
        -- fallback-ok: Only lambdas and parameterized globals represent callable values.
        _ -> False

smallOnlyExpr : Expr -> Bool
smallOnlyExpr =
    not
        << exprAny
            (\e ->
                case e of
                    EInt n -> n < intervalMin || n > intervalLimit
                    EWide _ -> True
                    -- fallback-ok: Only integer literals can exceed intervalLimit.
                    _ -> False
            )

isPlainSlot : InspectInfo -> Program -> Dict String ( Int, Int ) -> SlotSpec -> Bool
isPlainSlot info prog bounds sp =
    case sp of
        AnySlot -> True
        ExactSlot _ e0 -> plainData info prog bounds e0
        CtorSlot _ ss -> List.all (isPlainSlot info prog bounds) ss
        RecordSlot fs -> List.all (Tuple.second >> isPlainSlot info prog bounds) fs
        ListSlot el -> isPlainSlot info prog bounds el
        OptSlot _ ss -> List.all (isPlainSlot info prog bounds) ss
        UnionSlot ss -> List.all (isPlainSlot info prog bounds) ss
        -- fallback-ok: Range and Lin slots hold bounded integers, not plain data.
        _ -> False

isWideOrPlain : SlotSpec -> Bool
isWideOrPlain sp =
    case sp of
        AnySlot -> True
        LinSlot _ -> True
        RangeSlot lo hi -> inLim2 lo hi || (lo == safeMin && hi == safeMax)
        CtorSlot _ ss -> List.all isWideOrPlain ss
        RecordSlot fs -> List.all (Tuple.second >> isWideOrPlain) fs
        ListSlot el -> isWideOrPlain el
        OptSlot _ ss -> List.all isWideOrPlain ss
        UnionSlot ss -> List.all isWideOrPlain ss
        -- fallback-ok: Exact slots are not promoted into new UnionSlot members.
        _ -> False

inLim2 : Int -> Int -> Bool
inLim2 a b = a >= intervalMin && a <= intervalLimit && b >= intervalMin && b <= intervalLimit

inLim4 : Int -> Int -> Int -> Int -> Bool
inLim4 a b c d = inLim2 a b && inLim2 c d

isLinearStep : Int -> Int -> Int -> Int -> Bool
isLinearStep lo hi aLo aHi = (aLo >= lo && aHi > hi && aHi - hi <= 8 && (hi < 65536 || aLo > lo)) || (aHi <= hi && aLo < lo && lo - aLo <= 8 && (lo > -65536 || aHi < hi))

joinExactInterval : InspectInfo -> Program -> Dict String ( Int, Int ) -> Expr -> Expr -> Maybe SlotSpec
joinExactInterval info prog bounds p a =
    case ( evalInterval bounds p, evalInterval bounds a ) of
        ( IntervalBounded pLo pHi, IntervalBounded aLo aHi ) ->
            if inLim4 pLo pHi aLo aHi then
                if pLo == pHi && aLo == aHi then
                    if aLo >= 0 && pLo > aLo then
                        if pLo > 4 then Just (RangeSlot 0 pLo) else Nothing
                    else if aLo <= 0 && pLo < aLo then
                        if pLo < -4 then Just (RangeSlot pLo 0) else Nothing
                    else if aLo - pLo >= -8 && aLo - pLo <= 8 then Just (mkLin (min pLo aLo) (max pLo aLo))
                    else Just (RangeSlot (min pLo aLo) (max pLo aLo))
                else
                    let
                        lo2 = if aLo < pLo && aLo >= 0 && aHi <= pHi then 0 else min pLo aLo
                        hi2 = if aHi > pHi && aHi <= 0 && aLo >= pLo then 0 else max pHi aHi
                    in
                    Just (RangeSlot lo2 hi2)
            else Nothing
        ( IntervalUnknown, IntervalBounded aLo aHi ) ->
            if openSymbolic info prog bounds p && inLim2 aLo aHi then Just (if aLo < aHi then RangeSlot (min 0 aLo) (max 0 aHi) else mkLin aLo aHi)
            else if openSymbolic info prog bounds p && aLo == safeMin && aHi == safeMax then Just (RangeSlot safeMin safeMax)
            else Nothing
        ( IntervalBounded pLo pHi, IntervalUnknown ) ->
            if openSymbolic info prog bounds a && inLim2 pLo pHi then Just (if pLo < pHi then RangeSlot (min 0 pLo) (max 0 pHi) else mkLin pLo pHi)
            else Nothing
        -- fallback-ok: Non-interval exact slots are handled structurally by the caller.
        _ -> Nothing

slotOfExpr : InspectInfo -> Program -> Dict String ( Int, Int ) -> Expr -> SlotSpec
slotOfExpr info prog bounds expr0 =
    case expr0 of
        ECtor c xs -> if not (List.isEmpty xs) && c /= "::" then CtorSlot c (List.map (slotOfExpr info prog bounds) xs) else toSlot bounds expr0
        ERecord fs -> RecordSlot (List.map (\( k, v ) -> ( k, slotOfExpr info prog bounds v )) (sortedFields fs))
        -- fallback-ok: Non-constructor leaves use standard slot conversion or AnySlot when plain.
        _ -> if plainData info prog bounds expr0 then AnySlot else toSlot bounds expr0

joinRangeBound : Dict String ( Int, Int ) -> Int -> Int -> Expr -> Maybe SlotSpec
joinRangeBound bounds lo hi a =
    case evalInterval bounds a of
        IntervalBounded aLo aHi ->
            if inLim4 lo hi aLo aHi then
                if aLo >= 0 && aLo < lo && aHi <= hi then Just (RangeSlot 0 hi)
                else if aHi <= 0 && aHi > hi && aLo >= lo then Just (RangeSlot lo 0)
                else if isLinearStep lo hi aLo aHi then Just (mkLin (min lo aLo) (max hi aHi))
                else Just (RangeSlot (min lo aLo) (max hi aHi))
            else Nothing
        -- fallback-ok: Violated ranges only widen within intervalLimit.
        _ -> Nothing

joinSlot : InspectInfo -> Program -> Dict String ( Int, Int ) -> SlotSpec -> Expr -> Maybe SlotSpec
joinSlot info prog bounds spec a =
    let
        isOpen = openSymbolic info prog bounds
        isPlain = plainData info prog bounds
        joinMany subs xs = List.foldr (\( sp, x ) acc -> Maybe.map2 (::) (joinSlot info prog bounds sp x) acc) (Just []) (List.map2 Tuple.pair subs xs)
        joinRecord sfs fs =
            let ordered = sortedFields fs in
            if List.map Tuple.first sfs == List.map Tuple.first ordered then
                joinMany (List.map Tuple.second sfs) (List.map Tuple.second ordered) |> Maybe.map (\ss -> RecordSlot (List.map2 Tuple.pair (List.map Tuple.first sfs) ss))
            else Nothing
        joinListPair xs1 xs2 =
            let
                ( items1, tail1 ) = listSpine xs1
                ( items2, tail2 ) = listSpine xs2
                foldElem x acc = Maybe.andThen (\sp -> joinSlot info prog bounds sp x) acc
            in
            if (tail1 == ECtor "[]" [] || isOpen tail1) && (tail2 == ECtor "[]" [] || isOpen tail2) then
                case items1 ++ items2 of
                    first :: restElems ->
                        List.foldl foldElem (Just (ExactSlot (shapeKeyWith bounds first) first)) restElems
                            |> Maybe.andThen
                                (\elemSpec ->
                                    case elemSpec of
                                        ExactSlot _ e0 ->
                                            case evalInterval bounds e0 of
                                                IntervalBounded lo hi ->
                                                    if lo >= -1048575 && lo <= 1048575 && hi >= -1048575 && hi <= 1048575 then Just (ListSlot (mkLin lo hi))
                                                    else if inLim2 lo hi then Just (ListSlot (LinSlot (if lo >= 0 then WidePos else if hi <= 0 then WideNeg else WideBoth)))
                                                    else Nothing
                                                -- fallback-ok: Plain or structured single-shape list elements convert to a list slot.
                                                _ -> if isPlain e0 then Just AnySlot else Just (ListSlot (slotOfExpr info prog bounds e0))
                                        AnySlot -> Just AnySlot
                                        -- fallback-ok: Non-exact, non-any element slots wrap directly in ListSlot.
                                        _ -> Just (ListSlot elemSpec)
                                )
                    [] -> Just AnySlot
            else Nothing
    in
    if matchesSlot info prog bounds spec a then
        case spec of
            RecordSlot sfs ->
                case a of
                    ERecord fs -> joinRecord sfs fs
                    -- fallback-ok: A matched record slot always has ERecord shape.
                    _ -> Nothing
            OptSlot isMaybe subs ->
                case a of
                    ECtor c xs ->
                        if (isMaybe && c == "Just") || (not isMaybe && c == "Ok") then joinMany subs xs |> Maybe.map (OptSlot isMaybe)
                        else Just spec
                    -- fallback-ok: Matched option/result slots always have ECtor shape.
                    _ -> Nothing
            CtorSlot tag subs ->
                case a of
                    ECtor _ xs -> joinMany subs xs |> Maybe.map (CtorSlot tag)
                    -- fallback-ok: A matched CtorSlot always has matching ECtor shape.
                    _ -> Nothing
            ExactSlot k _ -> Just (ExactSlot k a)
            -- fallback-ok: Matched range, list, union and AnySlot entries remain unchanged.
            _ -> Just spec
    else
        case spec of
            RecordSlot sfs ->
                case a of
                    ERecord fs -> joinRecord sfs fs
                    -- fallback-ok: Open symbolic values promote a record slot into a UnionSlot preserving both shapes.
                    _ -> if isOpen a then Just (UnionSlot [ RecordSlot sfs, AnySlot ]) else Nothing
            ListSlot elemSpec ->
                case a of
                    ECtor "::" [ _, _ ] ->
                        let ( items, tail ) = listSpine a in
                        if tail == ECtor "[]" [] || isOpen tail then
                            List.foldl (\x acc -> Maybe.andThen (\sp -> joinSlot info prog bounds sp x) acc) (Just elemSpec) items |> Maybe.map ListSlot
                        else Nothing
                    -- fallback-ok: Non-cons values cannot refine a ListSlot.
                    _ -> Nothing
            OptSlot True subs ->
                case a of
                    ECtor "Just" xs -> if sameLength xs subs then joinMany subs xs |> Maybe.map (OptSlot True) else Nothing
                    -- fallback-ok: Open symbolic data promotes a Maybe slot into a UnionSlot preserving both shapes.
                    _ -> if isOpen a then Just (UnionSlot [ OptSlot True subs, AnySlot ]) else Nothing
            OptSlot False subs ->
                case a of
                    ECtor "Ok" xs -> if sameLength xs subs then joinMany subs xs |> Maybe.map (OptSlot False) else Nothing
                    -- fallback-ok: Open symbolic data promotes a Result slot into a UnionSlot preserving both shapes.
                    _ -> if isOpen a then Just (UnionSlot [ OptSlot False subs, AnySlot ]) else Nothing
            UnionSlot items ->
                let
                    step item ( merged, acc ) =
                        if merged || item == AnySlot then ( merged, item :: acc )
                        else
                            case joinSlot info prog bounds item a of
                                Just m -> ( True, m :: acc )
                                Nothing -> ( False, item :: acc )
                    ( didMerge, nextItems ) = List.foldr step ( False, [] ) items
                in
                if didMerge then Just (UnionSlot nextItems)
                else if fewerThan4 items && smallOnlyExpr a then
                    toReturnSlot info prog bounds a |> Maybe.andThen (\sNew -> if isWideOrPlain sNew then Just (UnionSlot (sNew :: items)) else Nothing)
                else Nothing
            CtorSlot tag subs ->
                if tag == "Just" && a == ECtor "Nothing" [] then Just (OptSlot True subs)
                else
                    case a of
                        ECtor "Err" xs ->
                            if tag == "Ok" && List.all isPlain xs then Just (OptSlot False subs)
                            else if isWideOrPlain (CtorSlot tag subs) then
                                toReturnSlot info prog bounds a |> Maybe.andThen (\s2 -> if isWideOrPlain s2 then Just (UnionSlot [ CtorSlot tag subs, s2 ]) else Nothing)
                            else Nothing
                        ECtor c xs ->
                            if c == tag && sameLength xs subs then joinMany subs xs |> Maybe.map (CtorSlot tag)
                            else if List.all (isPlainSlot info prog bounds) subs && isPlain a then Just AnySlot
                            else if isWideOrPlain (CtorSlot tag subs) then
                                toReturnSlot info prog bounds a |> Maybe.andThen (\s2 -> if isWideOrPlain s2 then Just (UnionSlot [ CtorSlot tag subs, s2 ]) else Nothing)
                            else Nothing
                        -- fallback-ok: Open symbolic data collapses plain constructors to AnySlot or promotes structured slots into UnionSlot.
                        _ ->
                            if List.all (isPlainSlot info prog bounds) subs && isPlain a then Just AnySlot
                            else if isOpen a || (isWideOrPlain (CtorSlot tag subs) && isPlain a) then Just (UnionSlot [ CtorSlot tag subs, AnySlot ])
                            else Nothing
            ExactSlot _ p ->
                case joinExactInterval info prog bounds p a of
                    Just res -> Just res
                    Nothing ->
                        case ( p, a ) of
                            ( ERecord fs1, ERecord fs2 ) ->
                                if not (isPlain p) || not (isPlain a) then joinRecord (List.map (\( k, x ) -> ( k, toSlot bounds x )) (sortedFields fs1)) fs2
                                else Just AnySlot
                            ( ECtor c1 xs1, ECtor c2 xs2 ) ->
                                if isPlain p && isPlain a then Just AnySlot
                                else if c1 == c2 then
                                    if c1 == "::" then joinListPair p a
                                    else if sameLength xs1 xs2 && not (List.isEmpty xs1) then joinMany (List.map (toSlot bounds) xs1) xs2 |> Maybe.map (CtorSlot c1)
                                    else Nothing
                                else
                                    case ( c1, c2 ) of
                                        ( "[]", "::" ) -> joinListPair p a
                                        ( "::", "[]" ) -> joinListPair p a
                                        ( "Just", "Nothing" ) -> Just (OptSlot True (List.map (\x -> ExactSlot (shapeKeyWith bounds x) x) xs1))
                                        ( "Nothing", "Just" ) -> Just (OptSlot True (List.map (\x -> ExactSlot (shapeKeyWith bounds x) x) xs2))
                                        ( "Ok", "Err" ) -> if List.all isPlain xs2 then Just (OptSlot False (List.map (\x -> ExactSlot (shapeKeyWith bounds x) x) xs1)) else Nothing
                                        ( "Err", "Ok" ) -> if List.all isPlain xs1 then Just (OptSlot False (List.map (\x -> ExactSlot (shapeKeyWith bounds x) x) xs2)) else Nothing
                                        -- fallback-ok: Other distinct constructors promote to UnionSlot when both sides are wide or plain.
                                        _ ->
                                            toReturnSlot info prog bounds p
                                                |> Maybe.andThen
                                                    (\s1 ->
                                                        toReturnSlot info prog bounds a |> Maybe.andThen (\s2 -> if isWideOrPlain s1 && isWideOrPlain s2 then Just (UnionSlot [ s1, s2 ]) else Nothing)
                                                    )
                            ( EVar v, ECtor c xs ) ->
                                if c == "::" && not (Dict.member v bounds) && not (isPlain a) then joinListPair p a
                                else if not (Dict.member v bounds) && not (List.isEmpty xs) && not (isPlain a) then joinMany (List.map (\_ -> ExactSlot "?" (EVar "$")) xs) xs |> Maybe.map (CtorSlot c)
                                else if isPlain p && isPlain a then Just AnySlot
                                else Nothing
                            ( EVar v, ERecord _ ) ->
                                if not (Dict.member v bounds) && not (hasArithCallable info prog a) && smallOnlyExpr a then toReturnSlot info prog bounds a |> Maybe.map (\sa -> UnionSlot [ sa, AnySlot ])
                                else if isPlain p && isPlain a then Just AnySlot
                                else Nothing
                            -- fallback-ok: Plain data widens to AnySlot; small structured data joining open symbolic preserves both in UnionSlot.
                            _ ->
                                if isPlain p && isPlain a then Just AnySlot
                                else if isOpen a && not (hasArithCallable info prog p) && smallOnlyExpr p then toReturnSlot info prog bounds p |> Maybe.map (\sp -> UnionSlot [ sp, AnySlot ])
                                else Nothing
            RangeSlot lo hi -> joinRangeBound bounds lo hi a
            LinSlot lb ->
                let ( _, lo, hi ) = linPair lb in
                case evalInterval bounds a of
                    IntervalBounded aLo aHi ->
                        if aLo < aHi && inLim4 lo hi aLo aHi then Just (RangeSlot (min lo aLo) (max hi aHi))
                        else Nothing
                    -- fallback-ok: Violated linear ranges only widen with bounded intervals within intervalLimit.
                    _ -> Nothing
            AnySlot ->
                if smallOnlyExpr a then toReturnSlot info prog bounds a |> Maybe.map (\s2 -> UnionSlot [ AnySlot, s2 ])
                else Nothing

isPurePrelude : InspectInfo -> Program -> String -> List Expr -> Bool
isPurePrelude info prog name actuals =
    let
        noCall xs = not (List.any (exprAny (isCallableNode prog)) xs)
        returnsFirstOrder e0 =
            case e0 of
                ELam _ _ -> False
                EGlobal g -> Maybe.map (\fn -> List.isEmpty fn.params && Set.member g info.firstOrder) (Dict.get g prog.funcs) == Just True
                EApp _ _ ->
                    let ( h, xs ) = unrollApp e0 in
                    case h of
                        ELam _ b -> returnsFirstOrder b
                        EGlobal g ->
                            ((Set.member g info.firstOrder || List.member g [ "Tuple.first", "Tuple.second", "Tuple.pair", "Basics.not", "List.head" ])
                                && Maybe.map (\fn -> List.length xs == List.length fn.params) (Dict.get g prog.funcs) == Just True
                            )
                                || (List.member g [ "Maybe.map", "Maybe.andThen", "Result.map", "Result.andThen" ]
                                        && (case xs of
                                                [ fnArg, _ ] -> safeMapper fnArg
                                                -- fallback-ok: Only saturated map/andThen calls with first-order mappers return first-order values.
                                                _ -> False
                                           )
                                   )
                        -- fallback-ok: Other application heads are not guaranteed first-order.
                        _ -> False
                ECtor _ xs -> List.all returnsFirstOrder xs
                ERecord fs -> List.all (Tuple.second >> returnsFirstOrder) fs
                EAccess r _ -> returnsFirstOrder r
                -- fallback-ok: Variables and literals cannot construct callable values.
                _ -> not (exprAny (isCallableNode prog) e0)
        safeMapper m =
            case m of
                EGlobal g -> Set.member g info.firstOrder || List.member g [ "Tuple.first", "Tuple.second", "Tuple.pair", "Basics.not", "List.head" ]
                ELam _ b -> returnsFirstOrder b
                EApp (EGlobal g) f0 -> List.member g [ "Maybe.map", "Maybe.andThen", "Result.map", "Result.andThen" ] && safeMapper f0
                -- fallback-ok: Only provably first-order mappers are guaranteed not to construct callable outputs.
                _ -> False
    in
    if List.member name [ "Dict.fromList", "Dict.get", "Dict.insert", "Dict.remove", "Dict.member", "Dict.keys", "Dict.union", "Dict.toList", "Set.fromList", "Set.member", "Set.insert", "Set.remove", "Set.union", "Set.diff", "Set.intersect", "Set.toList", "List.head", "List.reverse", "List.append", "List.isEmpty", "List.member", "Maybe.withDefault", "Result.withDefault" ] then noCall actuals
    else if List.member name [ "List.filter", "Dict.filter", "Set.filter", "List.all", "List.any" ] then noCall (List.drop 1 actuals)
    else if List.member name [ "List.map", "List.map2", "List.filterMap", "Maybe.map", "Result.map" ] then
        case actuals of
            m :: rest -> safeMapper m && noCall rest
            [] -> False
    else False

isPureZeroCall : InspectInfo -> Program -> InspectState -> String -> Expr -> List Expr -> Bool -> Bool -> Bool
isPureZeroCall info prog st name expr actuals isFirst purePrelude =
    (isFirst || purePrelude)
        && not (Set.member name info.arith)
        && not (Set.member name info.concrete)
        && not (List.any (exprHasFlag True info.concrete) actuals)
        && (Dict.isEmpty st.bounds || Set.foldl (\v ok -> ok && not (Dict.member v st.bounds)) True (freeVars expr))
        && not (List.any (hasArithCallable info prog) actuals)

type UnfoldStep
    = UAdvance Expr
    | UDefer CallFrame InspectState (Maybe Expr)
    | USelf (Maybe ( InspectState, Expr ))
    | UWiden (List SlotSpec)
    | UUnbounded
    | UBlocked

isConcreteMatch : Dict String VisitHistory -> String -> Bool -> Expr -> Bool
isConcreteMatch history historyKey hasConcrete body =
    case body of
        ECase (ECtor _ []) _ -> True
        ECase scrut (( _ :: _ :: _ ) as arms) ->
            if not hasConcrete && not (Dict.member historyKey history) then
                case single (matchArms Raw scrut arms) of
                    Just _ -> True
                    Nothing -> False
            else False
        -- fallback-ok: Non-case or single-arm recursive bodies always track call history.
        _ -> False

enterFixedStep : InspectInfo -> InspectState -> Program -> String -> Bool -> Bool -> String -> FuncDecl -> List Expr -> Int -> List SlotSpec -> Maybe UnfoldStep
enterFixedStep info st prog name isMutual isRec historyKey f actuals rounds specs =
    List.foldr (\( sp, a ) acc -> Maybe.map2 (::) (joinSlot info prog st.bounds sp a) acc) (Just []) (List.map2 Tuple.pair specs actuals)
        |> Maybe.andThen
            (\nextSpecs ->
                if rounds > 0 && nextSpecs == specs then Nothing
                else
                    let
                        ( revVals, nextPool ) = List.foldl (\sp ( vs, p ) -> let ( v, p2 ) = slotExpr sp p in ( v :: vs, p2 )) ( [], getPool st ) nextSpecs
                        wideBody = bindWide prog f.params (List.reverse revVals) f.body
                        freshSt = { st | history = Dict.insert historyKey (Fixed (rounds + 1) nextSpecs) st.history, bounds = nextPool.bounds, nextId = nextPool.nextId }
                        cf = { fnName = name, cacheable = not isMutual, inMutual = isMutual, isRec = isRec, canSummarize = False, pureZero = False, isPrelude = False, callKey = packKey ("$F:" ++ name) (List.map slotKey nextSpecs), learnKey = historyKey, actuals = actuals, fixed = Just nextSpecs }
                    in
                    Just (UDefer cf freshSt (Just wideBody))
            )

trySelfStep : InspectInfo -> InspectState -> Program -> String -> List Expr -> Maybe UnfoldStep
trySelfStep info st prog historyKey actuals =
    case st.selfSum of
        Just self ->
            if self.key == historyKey then
                if List.all identity (List.map2 (matchesSlot info prog st.bounds) self.specs actuals) then
                    case self.ret of
                        Nothing -> Just (USelf Nothing)
                        Just retSp -> let ( v, p2 ) = slotExpr retSp (getPool st) in Just (USelf (Just ( putPool p2 st, v )))
                else
                    case List.foldr (\( sp, a ) acc -> Maybe.map2 (::) (joinSlot info prog st.bounds sp a) acc) (Just []) (List.map2 Tuple.pair self.specs actuals) of
                        Just nextSpecs -> Just (UWiden nextSpecs)
                        Nothing -> Just UUnbounded
            else Nothing
        Nothing -> Nothing

bindActuals : InspectInfo -> InspectState -> Program -> Expr -> List String -> List Expr -> List Expr
bindActuals info st prog body params args = List.map2 (\p a -> bindArg (Inspect info st) prog a p body) params args

historyParts : Program -> Dict String ( Int, Int ) -> List Expr -> List String
historyParts prog bounds actuals =
    let
        isCallable a =
            case a of
                ELam _ _ -> True
                EGlobal g -> Maybe.map (\fn -> not (List.isEmpty fn.params)) (Dict.get g prog.funcs) == Just True
                EApp _ _ -> isValue prog a
                -- fallback-ok: Only closures, named functions and partial applications distinguish higher-order recursion frames.
                _ -> False
    in
    List.map (\a -> if isCallable a then shapeKeyWith bounds a else "") actuals

shapeKeys : Dict String ( Int, Int ) -> List Expr -> List String
shapeKeys bounds actuals = List.map (shapeKeyWith bounds) actuals

unfoldInspect : InspectInfo -> InspectState -> Program -> String -> FuncDecl -> Expr -> List Expr -> UnfoldStep
unfoldInspect info st prog name f expr args =
    let
        isFirst = Set.member name info.firstOrder
        isMutual = Dict.member name info.peers
        isRec = Set.member name info.recursive
        mkFrame cacheable canSum pureZero isPre callKey learnKey actuals fixed =
            { fnName = name, cacheable = cacheable, inMutual = isMutual, isRec = isRec, canSummarize = canSum, pureZero = pureZero, isPrelude = isPre, callKey = callKey, learnKey = learnKey, actuals = actuals, fixed = fixed }
    in
    if Num.exactRequired prog.target then
        let body = substMany (List.map2 Tuple.pair f.params args) f.body in
        if Set.isEmpty (freeVars expr) || not isRec then UAdvance body
        else if Dict.member name st.history then if exprHasFlag False info.arith expr then UBlocked else UAdvance (EVar "$")
        else UDefer (mkFrame False False False False (packKey name []) "" [] Nothing) { st | history = Dict.insert name (Seen []) st.history } (Just body)
    else if Set.isEmpty (freeVars expr) then UAdvance (substMany (List.map2 Tuple.pair f.params args) f.body)
    else
        let
            actuals = bindActuals info st prog f.body f.params args
            historyKey = packKey name (historyParts prog st.bounds actuals)
        in
        case trySelfStep info st prog historyKey actuals of
            Just progress -> progress
            Nothing ->
                let
                    isCaseBody =
                        case f.body of
                            ECase _ _ -> True
                            -- fallback-ok: Only case-headed bodies can trigger immediate concrete constructor matching.
                            _ -> False
                    hasConcrete = List.any (exprHasFlag True info.concrete) actuals
                in
                if isCaseBody && isConcreteMatch st.history historyKey hasConcrete (substMany (List.map2 Tuple.pair f.params actuals) f.body) then UAdvance (substMany (List.map2 Tuple.pair f.params actuals) f.body)
                else
                    let
                        purePrelude = isPurePrelude info prog name actuals
                        pureZero = isPureZeroCall info prog st name expr actuals isFirst purePrelude
                        canSum = isFirst && not (Set.member name st.active) && not (Dict.member historyKey st.history)
                    in
                    if not isRec then
                        if pureZero || Set.member name info.hasRec || Set.member name info.cached then UDefer (mkFrame True canSum pureZero purePrelude "" "" actuals Nothing) st Nothing
                        else UAdvance (substMany (List.map2 Tuple.pair f.params actuals) f.body)
                    else
                        case Dict.get historyKey st.history of
                            Nothing ->
                                if Dict.size st.history >= 64 then UUnbounded
                                else UDefer (mkFrame True canSum pureZero purePrelude "" historyKey actuals Nothing) { st | history = Dict.insert historyKey (Seen [ actuals ]) st.history } Nothing
                            Just (Seen prevList) ->
                                let curShapes = shapeKeys st.bounds actuals in
                                if List.any (\prev -> shapeKeys st.bounds prev == curShapes) prevList then UAdvance (EVar "$")
                                else
                                    case prevList of
                                        latest :: _ ->
                                            let
                                                oldest = List.foldl (\row _ -> row) latest prevList
                                                seedSlot o l =
                                                    case ( o, l ) of
                                                        ( EInt n, EInt m ) -> if (n > m && m >= 0) || (n < m && m <= 0) then toSlot st.bounds o else toSlot st.bounds l
                                                        -- fallback-ok: Non-monotonic columns seed from the latest call.
                                                        _ -> toSlot st.bounds l
                                            in
                                            case enterFixedStep info st prog name isMutual isRec historyKey f actuals 0 (List.map2 seedSlot oldest latest) of
                                                Just progStep -> progStep
                                                Nothing ->
                                                    if List.length prevList >= 8 then UUnbounded
                                                    else UDefer (mkFrame False False False False "" "" actuals Nothing) { st | history = Dict.insert historyKey (Seen (actuals :: prevList)) st.history } Nothing
                                        [] -> UDefer (mkFrame False False False False "" "" actuals Nothing) { st | history = Dict.insert historyKey (Seen [ actuals ]) st.history } Nothing
                            Just (Fixed rounds specs) ->
                                if List.all identity (List.map2 (matchesSlot info prog st.bounds) specs actuals) then UAdvance (EVar "$")
                                else if rounds >= 10 then UUnbounded
                                else
                                    case enterFixedStep info st prog name isMutual isRec historyKey f actuals rounds specs of
                                        Just progStep -> progStep
                                        Nothing -> UUnbounded

{-| Private names for lifted recursive let bindings. Source identifiers
cannot contain a dollar sign.
-}
localMarker : String -> String
localMarker name = ".$let_" ++ name ++ "_"

unrollApp : Expr -> ( Expr, List Expr )
unrollApp expr =
    let
        go e acc =
            case e of
                EApp f a -> go f (a :: acc)
                -- fallback-ok: Stop after peeling the application spine.
                _ -> ( e, acc )
    in
    go expr []

substMany : List ( String, Expr ) -> Expr -> Expr
substMany bindings body = substEnv (Dict.fromList bindings) body

lookupField : String -> List ( String, Expr ) -> Maybe Expr
lookupField key fields =
    case fields of
        [] -> Nothing
        ( k, v ) :: rest -> if k == key then Just v else lookupField key rest

applyRecordUpdates : List ( String, Expr ) -> List ( String, Expr ) -> List ( String, Expr )
applyRecordUpdates orig updates =
    -- fallback-ok: Unmentioned fields keep their original value during record update.
    List.map (\( k, v ) -> ( k, lookupField k updates |> Maybe.withDefault v )) orig

bindArmState : InspectState -> List ( String, Expr ) -> Expr -> ( InspectState, Expr )
bindArmState st bindings body =
    let
        stepBind ( k, val ) ( accBinds, cur ) =
            case val of
                EInt _ -> ( ( k, val ) :: accBinds, cur )
                EVar _ -> ( ( k, val ) :: accBinds, cur )
                -- fallback-ok: Non-atomic expressions with known intervals bind to fresh interval variables so guards can refine them.
                _ ->
                    case evalInterval cur.bounds val of
                        IntervalBounded lo hi ->
                            let v = "$r" ++ String.fromInt cur.nextId in ( ( k, EVar v ) :: accBinds, { cur | bounds = Dict.insert v ( lo, hi ) cur.bounds, nextId = cur.nextId + 1 } )
                        -- fallback-ok: Unbounded bindings stay untouched.
                        _ -> ( ( k, val ) :: accBinds, cur )
        ( mapped, nextSt ) = List.foldl stepBind ( [], st ) bindings
    in
    ( nextSt, substMany mapped body )

matchArms : Evaluation -> Expr -> List ( Pattern, Expr ) -> Progress
matchArms mode scrut arms =
    let
        select prior remaining =
            case remaining of
                [] ->
                    case ( mode, prior ) of
                        ( Inspect _ _, _ :: _ ) -> Alternatives True [ scrut ] (List.reverse prior) []
                        -- fallback-ok: Only inspection explores multiple case arms.
                        _ -> Blocked
                ( pat, body ) :: rest ->
                    case inspectPattern pat scrut of
                        Mismatch -> select prior rest
                        Matched True bindings ->
                            case mode of
                                Inspect _ st ->
                                    let ( nextSt, next ) = bindArmState st bindings body in
                                    if List.isEmpty prior && nextSt.nextId == st.nextId then Advanced (not (List.isEmpty bindings)) next
                                    else Alternatives True [] (List.reverse (( nextSt, next ) :: prior)) []
                                -- fallback-ok: Raw and Total perform direct substitution.
                                _ -> if List.isEmpty prior then Advanced True (substMany bindings body) else Blocked
                        Matched False bindings ->
                            case mode of
                                Inspect _ st -> select (bindArmState st bindings body :: prior) rest
                                -- fallback-ok: Real reduction cannot pass an undecided arm.
                                _ -> Blocked
    in
    select [] arms

integer : Expr -> Maybe Num.Value
integer e =
    case e of
        EInt n -> Just (Num.Small n)
        EWide n -> Just (Num.Wide n)

        -- fallback-ok: Only integer values can be reduced.
        _ -> Nothing

operation : PrimOp -> List Expr -> Maybe ( Num.Operation, Expr, Expr )
operation op args =
    case ( op, args ) of
        ( PAdd, [ x, y ] ) -> Just ( Num.Add, x, y )
        ( PSub, [ x, y ] ) -> Just ( Num.Subtract, x, y )
        ( PMul, [ x, y ] ) -> Just ( Num.Multiply, x, y )
        ( PIntDiv, [ x, y ] ) -> Just ( Num.Divide, x, y )
        ( PModBy, [ x, y ] ) -> Just ( Num.Modulus, x, y )
        ( PNeg, [ x ] ) -> Just ( Num.Multiply, EInt -1, x )

        -- fallback-ok: Other primitives do not perform integer arithmetic.
        _ -> Nothing

evalPrim : Num.Target -> PrimOp -> List Expr -> Maybe Expr
evalPrim target op args =
    case ( op, args ) of
        ( PEq, [ a, b ] ) -> evalStructEq a b |> Maybe.map EBool
        ( PNeq, [ a, b ] ) -> evalStructEq a b |> Maybe.map (not >> EBool)
        ( PLt, [ a, b ] ) -> compareGround a b |> Maybe.map (\order -> EBool (order == LT))
        ( PLe, [ a, b ] ) -> compareGround a b |> Maybe.map (\order -> EBool (order /= GT))
        ( PGt, [ a, b ] ) -> compareGround a b |> Maybe.map (\order -> EBool (order == GT))
        ( PGe, [ a, b ] ) -> compareGround a b |> Maybe.map (\order -> EBool (order /= LT))
        ( PNot, [ EBool b ] ) -> Just (EBool (not b))
        ( PAppend, [ EString a, EString b ] ) ->
            if String.length a + String.length b < 65535 then Just (EString (a ++ b))
            else Nothing
        ( PAppend, [ ECtor "[]" [], ys ] ) -> Just ys
        ( PAppend, [ ECtor "::" [ h, t ], ys ] ) -> Just (ECtor "::" [ h, EPrim PAppend [ t, ys ] ])
        ( PStrLen, [ EString s ] ) -> Just (EInt (String.length s))

        -- fallback-ok: Arithmetic requires a recognized shape and two integer values.
        _ ->
            operation op args
                |> Maybe.andThen (\( kind, x, y ) -> Maybe.map2 (Num.calculate target kind) (integer x) (integer y))
                |> Maybe.andThen identity
                |> Maybe.map
                    (\n ->
                        case n of
                            Num.Small small -> EInt small
                            Num.Wide wide -> EWide wide
                    )

asWord : Expr -> Maybe I.Int64
asWord = integer >> Maybe.andThen Num.word

compareGround : Expr -> Expr -> Maybe Order
compareGround a b =
    case ( a, b ) of
        ( EInt x, EInt y ) -> Just (compare x y)
        ( EWide _, _ ) -> Maybe.map2 I.order (asWord a) (asWord b)
        ( EInt _, EWide _ ) -> Maybe.map2 I.order (asWord a) (asWord b)
        ( EChar x, EChar y ) -> Just (compare x y)
        ( EString x, EString y ) -> Just (compare x y)
        ( ECtor "[]" [], ECtor "[]" [] ) -> Just EQ
        ( ECtor "[]" [], ECtor "::" _ ) -> Just LT
        ( ECtor "::" _, ECtor "[]" [] ) -> Just GT
        ( ECtor "::" [ x, xs ], ECtor "::" [ y, ys ] ) ->
            case compareGround x y of
                Just EQ -> compareGround xs ys
                order -> order
        ( ECtor c xs, ECtor d ys ) ->
            if c == d && List.member c [ "Pair", "Triple" ] then compareItems xs ys
            else Nothing

        -- fallback-ok: A comparison must have a common supported ground shape.
        _ -> Nothing

compareItems : List Expr -> List Expr -> Maybe Order
compareItems xs ys =
    case ( xs, ys ) of
        ( [], [] ) -> Just EQ
        ( x :: xt, y :: yt ) ->
            case compareGround x y of
                Just EQ -> compareItems xt yt
                order -> order

        -- fallback-ok: Mismatched comparison shapes supply no order.
        _ -> Nothing

{-| Stop at the first undecidable comparison. A later difference must
never turn an earlier function comparison into a successful reduction.
-}
evalStructEq : Expr -> Expr -> Maybe Bool
evalStructEq a b =
    case ( a, b ) of
        ( EInt x, EInt y ) -> Just (x == y)
        ( EWide _, _ ) -> Maybe.map2 (==) (integer a) (integer b)
        ( EInt _, EWide _ ) -> Just False
        ( EBool x, EBool y ) -> Just (x == y)
        ( EString x, EString y ) -> Just (x == y)
        ( EChar x, EChar y ) -> Just (x == y)
        ( EUnit, EUnit ) -> Just True
        ( ECtor "::" [ x, xs ], ECtor "::" [ y, ys ] ) ->
            case evalStructEq x y of
                Just True -> evalStructEq xs ys
                result -> result
        ( ECtor c xs, ECtor d ys ) ->
            if c == d then equalItems xs ys
            else Just False
        ( ERecord xs, ERecord ys ) ->
            let
                left = List.sortBy Tuple.first xs
                right = List.sortBy Tuple.first ys
            in
            if fieldNamesUnique xs && fieldNamesUnique ys && List.map Tuple.first left == List.map Tuple.first right then equalItems (List.map Tuple.second left) (List.map Tuple.second right)
            else Nothing

        -- fallback-ok: Equality requires a supported pair of ground values.
        _ -> Nothing

equalItems : List Expr -> List Expr -> Maybe Bool
equalItems xs ys =
    case ( xs, ys ) of
        ( [], [] ) -> Just True
        ( x :: xt, y :: yt ) ->
            case evalStructEq x y of
                Just True -> equalItems xt yt
                result -> result

        -- fallback-ok: A mismatched argument shape cannot prove equality.
        _ -> Nothing

{-| Conservative structural termination check for a function declaration:
no mutual recursion cycle through other functions in `prog.funcs`, and either
the function is non-recursive (never calls itself), OR there exists a parameter
`p` such that every recursive self-call passes a strict structural subterm
variable extracted from `p` via `case` pattern matching on an ADT constructor
with a recursive field.
-}
hasMutualCycle : Program -> FuncDecl -> Bool
hasMutualCycle prog func = Graph.hasMutualCycle globals prog.funcs func

isStructurallyTerminating : Program -> FuncDecl -> Bool
isStructurallyTerminating prog func = dependenciesTotal prog func && not (hasMutualCycle prog func) && recursionDescends prog func

recursionDescends : Program -> FuncDecl -> Bool
recursionDescends prog func =
    if not (Set.member func.name (globals func.body)) then True
    else
        List.indexedMap Tuple.pair func.params |> List.any (\( idx, param ) -> allCallsDescendOn prog func.name idx param Set.empty func.body)

dependencyOrder : Dict String FuncDecl -> List FuncDecl
dependencyOrder = Graph.orderBy globals

{-| Reject every value in an eager component. Retain the responsible
edges so proof declarations receive their own diagnostics before erasure.
-}
initializationErrors : Dict String FuncDecl -> Dict String String
initializationErrors declarations =
    let
        eager = references Eager
        check group errors =
            let
                names = Set.fromList (List.map .name group)
                checkOne fn acc =
                    case Set.toList (Set.intersect names (eager fn.body)) of
                        other :: _ -> Dict.insert fn.name (fn.name ++ ": cyclic value initialization with unverified " ++ other) acc
                        [] -> acc
            in
            List.foldl checkOne errors group
    in
    Dict.filter (\_ fn -> List.isEmpty fn.params) declarations |> Graph.components eager |> List.foldl check Dict.empty

allCallsDescendOn : Program -> String -> Int -> String -> Set String -> Expr -> Bool
allCallsDescendOn prog target paramIdx paramName smaller expr =
    let
        check = allCallsDescendOn prog target paramIdx paramName smaller
        checkHOIterator fnArg collArg extraArgs =
            case collArg of
                EVar c ->
                    if Set.member c smaller then
                        let
                            fnOk =
                                case fnArg of
                                    ELam elemVar body -> elemVar /= paramName && allCallsDescendOn prog target paramIdx paramName (Set.insert elemVar smaller) body
                                    -- fallback-ok: A named iterator callback may be partially applied.
                                    _ ->
                                        let ( fHead, fArgs ) = unrollApp fnArg in
                                        case fHead of
                                            EGlobal name -> if name == target && List.length fArgs == paramIdx then List.all check fArgs else check fnArg
                                            -- fallback-ok: Check computed callbacks without assuming a descent.
                                            _ -> check fnArg
                        in
                        fnOk && List.all check extraArgs
                    else check fnArg && check collArg && List.all check extraArgs
                -- fallback-ok: Only a known variable carries descent evidence.
                _ -> check fnArg && check collArg && List.all check extraArgs
    in
    case expr of
        EGlobal name -> name /= target
        ECtor "::" [ _, _ ] -> let ( items, tail ) = listSpine expr in List.all check items && check tail
        ECtor _ args -> List.all check args
        ERecord fields -> List.all (Tuple.second >> check) fields
        EAccess r _ -> check r
        EUpdate r fields -> check r && List.all (Tuple.second >> check) fields
        ELam x body -> x /= paramName && allCallsDescendOn prog target paramIdx paramName (Set.remove x smaller) body
        EApp _ _ ->
            let ( head, args ) = unrollApp expr in
            case head of
                EGlobal name ->
                    if name == target then
                        (case listAt paramIdx args of
                            Just (EVar argName) -> Set.member argName smaller
                            -- fallback-ok: An unknown recursive argument cannot establish descent.
                            _ -> False
                        ) && List.all check args
                    else if List.member name [ "List.all", "List.any", "List.map", "List.filter", "List.concatMap", "List.filterMap" ] then
                        case args of
                            [ fnArg, collArg ] -> checkHOIterator fnArg collArg []
                            -- fallback-ok: An unsaturated iterator gets no extra descent evidence.
                            _ -> List.all check args
                    else if List.member name [ "List.foldl", "List.foldr" ] then
                        case args of
                            [ fnArg, initArg, collArg ] -> checkHOIterator fnArg collArg [ initArg ]
                            -- fallback-ok: A partial fold gets no extra descent evidence.
                            _ -> List.all check args
                    else if name == "List.map2" then
                        case args of
                            [ fnArg, c1, c2 ] -> checkHOIterator fnArg c1 [ c2 ]
                            -- fallback-ok: A partial map gets no extra descent evidence.
                            _ -> List.all check args
                    else List.all check args
                -- fallback-ok: Inspect the computed head as well as every argument.
                _ -> check head && List.all check args
        ELet x _ rhs body -> check rhs && x /= paramName && allCallsDescendOn prog target paramIdx paramName (Set.remove x smaller) body
        EIf c t f -> check c && check t && check f
        ECase scrut arms ->
            check scrut && List.all (\( pat, body ) -> let bound = patternVars pat in not (Set.member paramName bound) && allCallsDescendOn prog target paramIdx paramName (Set.union (Set.diff smaller bound) (extractSmallerFromCase prog paramName smaller scrut pat)) body) arms
        EPrim _ args -> List.all check args
        -- fallback-ok: Atomic variables and literals contain no recursive calls.
        _ -> True

extractSmallerFromCase : Program -> String -> Set String -> Expr -> Pattern -> Set String
extractSmallerFromCase prog paramName smaller scrut pat =
    case ( scrut, pat ) of
        ( EVar v, _ ) ->
            if Set.member v smaller then patternVars pat
            else if v == paramName then strictSubtermVars prog pat
            else Set.empty
        ( ECtor c1 sArgs, PCtor c2 pArgs ) ->
            if c1 == c2 && List.length sArgs == List.length pArgs then
                List.map2 (\s p -> extractSmallerFromCase prog paramName smaller s p) sArgs pArgs |> List.foldl Set.union Set.empty
            else Set.empty
        ( _, PAs inner _ ) -> extractSmallerFromCase prog paramName smaller scrut inner

        -- fallback-ok: Only a recognized decomposition supplies smaller terms.
        _ -> Set.empty

{-| Only variables bound strictly INSIDE a constructor pattern (never a top-level
`PVar` or `PAs` alias representing the whole scrutinee!) count as smaller.
-}
strictSubtermVars : Program -> Pattern -> Set String
strictSubtermVars prog pat =
    case pat of
        PCtor _ subPats ->
            -- A structural size proof may descend through any proper child.
            -- This does not grant a logical IH on a container of children.
            List.foldl (patternVars >> Set.union) Set.empty subPats
        PAs inner _ -> strictSubtermVars prog inner

        -- fallback-ok: Only strict constructor fields can establish descent.
        _ -> Set.empty

listAt : Int -> List a -> Maybe a
listAt n xs =
    if n < 0 then Nothing
    else
        case xs of
            [] -> Nothing
            x :: rest ->
                if n == 0 then Just x
                else listAt (n - 1) rest

{-| Human-readable pretty printer for Core Elm expressions.
-}
exprToString : Expr -> String
exprToString expr =
    case expr of
        EVar x -> x
        EGlobal name -> name
        EInt n -> String.fromInt n
        EWide n -> I.toString n
        EBool True -> "True"
        EBool False -> "False"
        EString s -> "\"" ++ s ++ "\""
        EChar c -> "'" ++ String.fromChar c ++ "'"
        EUnit -> "()"
        ECtor "[]" [] -> "[]"
        ECtor "::" [ _, _ ] ->
            let ( items, tail ) = listSpine expr in "(" ++ String.join " :: " (List.map exprToString items ++ [ exprToString tail ]) ++ ")"
        ECtor "Pair" [ a, b ] -> "( " ++ exprToString a ++ ", " ++ exprToString b ++ " )"
        ECtor c [] -> c
        ECtor c args -> "(" ++ c ++ " " ++ String.join " " (List.map exprToString args) ++ ")"
        ERecord fields -> "{ " ++ String.join ", " (List.map (\( k, v ) -> k ++ " = " ++ exprToString v) fields) ++ " }"
        EAccess r f -> exprToString r ++ "." ++ f
        EUpdate r fields -> "{ " ++ exprToString r ++ " | " ++ String.join ", " (List.map (\( k, v ) -> k ++ " = " ++ exprToString v) fields) ++ " }"
        ELam x b -> "(\\" ++ x ++ " -> " ++ exprToString b ++ ")"
        EApp f a -> "(" ++ exprToString f ++ " " ++ exprToString a ++ ")"
        ELet x _ rhs body -> "(let " ++ x ++ " = " ++ exprToString rhs ++ " in " ++ exprToString body ++ ")"
        EIf c t f -> "(if " ++ exprToString c ++ " then " ++ exprToString t ++ " else " ++ exprToString f ++ ")"
        ECase s _ -> "(case " ++ exprToString s ++ " of ...)"
        EPrim op args -> primToString op args

type Notation
    = Unary String
    | Infix String
    | Prefix String

primToString : PrimOp -> List Expr -> String
primToString op args =
    case ( Tuple.second (primitive op), args ) of
        ( Unary symbol, [ a ] ) -> "(" ++ symbol ++ exprToString a ++ ")"
        ( Infix symbol, [ a, b ] ) -> "(" ++ exprToString a ++ " " ++ symbol ++ " " ++ exprToString b ++ ")"
        ( Prefix name, [ a, b ] ) -> "(" ++ name ++ " " ++ exprToString a ++ " " ++ exprToString b ++ ")"

        -- fallback-ok: Malformed primitives get a diagnostic label only.
        _ -> "<prim>"

{-| Prefix lengths make keys injective even for identifiers and strings
containing delimiters. A separate alpha mode encodes bound occurrences by
lexical depth. Free names and program constants use disjoint tags.
-}
packKey : String -> List String -> String
packKey tag parts = tag ++ String.concat (List.map (\s -> String.fromInt (String.length s) ++ ":" ++ s) parts)

sortKey : Sort -> String
sortKey sort =
    let pack s = String.fromInt (String.length s) ++ ":" ++ s in
    case sort of
        Generic name -> "g" ++ pack name
        Restricted req name -> "r" ++ pack (requirementName req) ++ pack name
        Rigid req name ->
            -- fallback-ok: Unconstrained variables use the empty constraint tag.
            "s" ++ pack (Maybe.map requirementName req |> Maybe.withDefault "") ++ pack name
        Named name args -> "n" ++ pack name ++ String.concat (List.map (sortKey >> pack) args)
        Fields row fields ->
            -- fallback-ok: A missing row variable denotes a closed record.
            (Maybe.map (\x -> "o" ++ pack x) row |> Maybe.withDefault "c")
                ++ String.concat (List.map (\( k, t ) -> pack k ++ pack (sortKey t)) fields)

structuralKey : Expr -> String
structuralKey = exprKey ExactKey Dict.empty 0

equivalent : Expr -> Expr -> Bool
equivalent left right = left == right || exprKey AlphaKey Dict.empty 0 left == exprKey AlphaKey Dict.empty 0 right

type KeyMode
    = ExactKey
    | AlphaKey
    | ShapeKey (Dict String ( Int, Int ))

exprKey : KeyMode -> Dict String Int -> Int -> Expr -> String
exprKey mode scope depth expr =
    let
        alpha = mode /= ExactKey
        go = exprKey mode scope depth
        binder x =
            if alpha then ""
            else x
        under names body =
            let ( nextScope, nextDepth ) = List.foldl (\n ( sc, d ) -> ( Dict.insert n d sc, d + 1 )) ( scope, depth ) names in exprKey mode nextScope nextDepth body
        fields = List.map (\( k, v ) -> packKey "k" [ k, go v ])
        arm ( pattern, body ) =
            let ( shape, names ) = patternKey alpha pattern in packKey "m" [ shape, under names body ]
    in
    case expr of
        EVar x ->
            case ( mode, Dict.get x scope ) of
                ( ExactKey, _ ) -> packKey "v" [ x ]
                ( _, Just i ) -> packKey "d" [ String.fromInt i ]
                ( AlphaKey, Nothing ) -> packKey "v" [ x ]
                ( ShapeKey bounds, Nothing ) ->
                    case Dict.get x bounds of
                        Just ( lo, hi ) -> packKey "b" [ String.fromInt lo, String.fromInt hi ]
                        Nothing -> "?"
        EGlobal name -> packKey "g" [ name ]
        EInt n -> packKey "i" [ String.fromInt n ]
        EWide n -> packKey "w" [ I.toString n ]
        EBool True -> "t"
        EBool False -> "f"
        EString s -> packKey "s" [ s ]
        EChar c -> packKey "c" [ String.fromChar c ]
        EUnit -> "u"
        ECtor "::" [ _, _ ] ->
            let ( items, tail ) = listSpine expr in packKey "l" (go tail :: List.map go items)
        ECtor c args -> packKey "C" (c :: List.map go args)
        ERecord fs -> packKey "R" (fields fs)
        EAccess r f -> packKey "a" [ go r, f ]
        EUpdate r fs -> packKey "U" (go r :: fields fs)
        ELam x b -> packKey "L" [ binder x, under [ x ] b ]
        EApp f a -> packKey "A" [ go f, go a ]
        ELet x signature rhs b ->
            -- fallback-ok: A missing annotation has a distinct empty encoding.
            packKey "B" [ binder x, Maybe.map sortKey signature |> Maybe.withDefault "", go rhs, under [ x ] b ]
        EIf c t f -> packKey "I" [ go c, go t, go f ]
        ECase scrut arms -> packKey "M" (go scrut :: List.map arm arms)
        EPrim op args -> packKey "P" (primName op :: List.map go args)

patternKey : Bool -> Pattern -> ( String, List String )
patternKey alpha pat =
    let
        binder name =
            if alpha then ""
            else name
    in
    case pat of
        PWild -> ( "_", [] )
        PVar v -> ( packKey "v" [ binder v ], [ v ] )
        PInt i -> ( packKey "i" [ String.fromInt i ], [] )
        PUnit -> ( "u", [] )
        PBool True -> ( "t", [] )
        PBool False -> ( "f", [] )
        PChar c -> ( packKey "c" [ String.fromChar c ], [] )
        PString s -> ( packKey "s" [ s ], [] )
        PAs p x ->
            let ( shape, names ) = patternKey alpha p in ( packKey "a" [ shape, binder x ], x :: names )
        PRecord fields -> ( packKey "r" (List.map (\( f, v ) -> packKey "k" [ f, binder v ]) fields), List.map Tuple.second fields )
        PCtor c ps ->
            let parts = List.map (patternKey alpha) ps in ( packKey "C" (c :: List.map Tuple.first parts), List.concatMap Tuple.second parts )

primName : PrimOp -> String
primName = primitive >> Tuple.first

primitive : PrimOp -> ( String, Notation )
primitive op =
    case op of
        PAdd -> ( "PAdd", Infix "+" )
        PSub -> ( "PSub", Infix "-" )
        PMul -> ( "PMul", Infix "*" )
        PIntDiv -> ( "PIntDiv", Infix "//" )
        PModBy -> ( "PModBy", Prefix "modBy" )
        PNeg -> ( "PNeg", Unary "-" )
        PEq -> ( "PEq", Infix "==" )
        PNeq -> ( "PNeq", Infix "/=" )
        PLt -> ( "PLt", Infix "<" )
        PLe -> ( "PLe", Infix "<=" )
        PGt -> ( "PGt", Infix ">" )
        PGe -> ( "PGe", Infix ">=" )
        PAnd -> ( "PAnd", Infix "&&" )
        POr -> ( "POr", Infix "||" )
        PNot -> ( "PNot", Unary "not " )
        PAppend -> ( "PAppend", Infix "++" )
        PStrLen -> ( "PStrLen", Unary "String.length " )
