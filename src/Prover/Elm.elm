module Prover.Elm exposing
    ( Binder
    , CtorDecl
    , Expr(..)
    , FuncDecl
    , Pattern(..)
    , PrimOp(..)
    , Program
    , Requirement(..)
    , Sort(..)
    , TypeDecl
    , addFunc
    , addType
    , admitStructural
    , dependenciesTotal
    , emptyProgram
    , equivalent
    , exprToString
    , fieldNamesUnique
    , freeVars
    , hasMutualCycle
    , headsDistinct
    , isSafeInt
    , isStructurallyTerminating
    , isTotalExpr
    , isValue
    , listFrom
    , listSpine
    , matchPattern
    , patternVars
    , preludeProgram
    , primName
    , recursionDescends
    , requirementName
    , safeArithmetic
    , safeMax
    , safeMin
    , sortKey
    , stepRaw
    , stepTotal
    , structuralKey
    , subst
    , substMany
    , validFuel
    , variable
    , withinTermBudget
    )

{-| Core Elm expression AST, capture-avoiding substitution, exact 53-bit
call-by-value small-step operational semantics, and structural totality
checking.

This module depends only on `elm/core` so it can be audited directly by humans
and lowered into itself during `elm-prove self-check`.

-}

import Dict exposing (Dict)
import Set exposing (Set)


type alias CtorDecl =
    { name : String
    , arity : Int
    }


type alias TypeDecl =
    { name : String
    , ctors : List CtorDecl
    }


type alias FuncDecl =
    { name : String
    , params : List String
    , body : Expr
    , isTotal : Bool
    }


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
    = Ordered
    | Equality
    | Appendable
    | OrderedAppend
    | EqualityAppend


requirementName : Requirement -> String
requirementName requirement =
    case requirement of
        Ordered ->
            "comparable"

        Equality ->
            "equatable"

        Appendable ->
            "appendable"

        OrderedAppend ->
            "compappend"

        EqualityAppend ->
            "eqappend"


type alias Binder =
    { name : String
    , sort : Sort
    }


type alias Program =
    { types : Dict String TypeDecl
    , funcs : Dict String FuncDecl
    , signatures : Dict String Sort
    , constructors : Dict String Sort
    }


type PrimOp
    = PAdd
    | PSub
    | PMul
    | PIntDiv
    | PModBy
    | PNeg
    | PEq
    | PNeq
    | PLt
    | PLe
    | PGt
    | PGe
    | PAnd
    | POr
    | PNot
    | PAppend
    | PStrLen


type Pattern
    = PWild
    | PVar String
    | PInt Int
    | PBool Bool
    | PString String
    | PChar Char
    | PUnit
    | PCtor String (List Pattern)
    | PAs Pattern String
    | PRecord (List ( String, String ))


type Expr
    = EVar String
    | EGlobal String
    | EInt Int
    | EBool Bool
    | EString String
    | EChar Char
    | EUnit
    | ECtor String (List Expr)
    | ERecord (List ( String, Expr ))
    | EAccess Expr String
    | EUpdate Expr (List ( String, Expr ))
    | ELam String Expr
    | EApp Expr Expr
    | ELet String (Maybe Sort) Expr Expr
    | EIf Expr Expr Expr
    | ECase Expr (List ( Pattern, Expr ))
    | EPrim PrimOp (List Expr)


safeMax : Int
safeMax =
    9007199254740991


safeMin : Int
safeMin =
    -9007199254740991


isSafeInt : Int -> Bool
isSafeInt n =
    n >= safeMin && n <= safeMax


{-| Fuel is supplied by untrusted certificates. The per-chain bound limits
both the number of intermediate terms and the expanded LCF trace.
-}
validFuel : Int -> Bool
validFuel n =
    n >= 0 && n <= 65536


variable : String -> Bool
variable name =
    not (String.isEmpty name || String.contains "." name)


fieldNamesUnique : List ( String, a ) -> Bool
fieldNamesUnique fields =
    Set.size (Set.fromList (List.map Tuple.first fields)) == List.length fields


listSpine : Expr -> ( List Expr, Expr )
listSpine expr =
    let
        collect rev current =
            case current of
                ECtor "::" [ h, t ] ->
                    collect (h :: rev) t

                _ ->
                    ( List.reverse rev, current )
    in
    collect [] expr


listFrom : List Expr -> Expr -> Expr
listFrom items tail =
    List.foldr (\h t -> ECtor "::" [ h, t ]) tail items


emptyProgram : Program
emptyProgram =
    { types = Dict.empty
    , funcs = Dict.empty
    , signatures = Dict.empty
    , constructors = Dict.empty
    }


addType : TypeDecl -> Program -> Program
addType decl prog =
    { prog | types = Dict.insert decl.name decl prog.types }


addFunc : FuncDecl -> Program -> Program
addFunc decl prog =
    { prog | funcs = Dict.insert decl.name decl prog.funcs }


{-| A collection has a nominal public type even during reduction. Only
its private implementation uses a list. Keeping this boundary in the AST
lets the kernel type-check every individual transition, including nested
reductions such as a dictionary passed to another function.
-}
addCollection : String -> List String -> Bool -> FuncDecl -> Program -> Program
addCollection tag inputs packed fn prog =
    let
        internal =
            "$" ++ fn.name

        argument name =
            if List.member name inputs then
                EVar ("$items_" ++ name)

            else
                EVar name

        call =
            List.foldl (\name f -> EApp f (argument name)) (EGlobal internal) fn.params

        unpack name body =
            ECase (EVar name) [ ( PCtor tag [ PVar ("$items_" ++ name) ], body ) ]

        implementation =
            if packed then
                ECtor tag [ call ]

            else
                call
    in
    prog
        |> addFunc { fn | name = internal }
        |> addFunc { fn | body = List.foldr unpack implementation inputs }


{-| Standard Elm prelude types and pure algebraic models of core functions.
-}
preludeProgram : Program
preludeProgram =
    emptyProgram
        |> addType
            { name = "Bool"
            , ctors =
                [ { name = "True", arity = 0 }
                , { name = "False", arity = 0 }
                ]
            }
        |> addType
            { name = "Unit"
            , ctors = [ { name = "()", arity = 0 } ]
            }
        |> addType
            { name = "Nat"
            , ctors =
                [ { name = "Zero", arity = 0 }
                , { name = "Succ", arity = 1 }
                ]
            }
        |> addType
            { name = "List"
            , ctors =
                [ { name = "[]", arity = 0 }
                , { name = "::", arity = 2 }
                ]
            }
        |> addType
            { name = "Maybe"
            , ctors =
                [ { name = "Nothing", arity = 0 }
                , { name = "Just", arity = 1 }
                ]
            }
        |> addType
            { name = "Result"
            , ctors =
                [ { name = "Err", arity = 1 }
                , { name = "Ok", arity = 1 }
                ]
            }
        |> addType
            { name = "Order"
            , ctors =
                [ { name = "LT", arity = 0 }
                , { name = "EQ", arity = 0 }
                , { name = "GT", arity = 0 }
                ]
            }
        |> addType
            { name = "Pair"
            , ctors = [ { name = "Pair", arity = 2 } ]
            }
        |> addType
            { name = "Triple"
            , ctors = [ { name = "Triple", arity = 3 } ]
            }
        |> addFunc
            { name = "Basics.modBy"
            , params = [ "modulus", "value" ]
            , body = EPrim PModBy [ EVar "modulus", EVar "value" ]
            , isTotal = False
            }
        |> addFunc
            { name = "Basics.negate"
            , params = [ "value" ]
            , body = EPrim PNeg [ EVar "value" ]
            , isTotal = True
            }
        |> addFunc
            { name = "String.length"
            , params = [ "s" ]
            , body = EPrim PStrLen [ EVar "s" ]
            , isTotal = True
            }
        |> addFunc
            { name = "Basics.not"
            , params = [ "b" ]
            , body = EPrim PNot [ EVar "b" ]
            , isTotal = True
            }
        |> addFunc
            { name = "Basics.identity"
            , params = [ "x" ]
            , body = EVar "x"
            , isTotal = True
            }
        |> addFunc
            { name = "Basics.always"
            , params = [ "x", "_" ]
            , body = EVar "x"
            , isTotal = True
            }
        |> addFunc
            { name = "Tuple.pair"
            , params = [ "a", "b" ]
            , body = ECtor "Pair" [ EVar "a", EVar "b" ]
            , isTotal = True
            }
        |> addFunc
            { name = "Tuple.first"
            , params = [ "p" ]
            , body = ECase (EVar "p") [ ( PCtor "Pair" [ PVar "a", PWild ], EVar "a" ) ]
            , isTotal = True
            }
        |> addFunc
            { name = "Tuple.second"
            , params = [ "p" ]
            , body = ECase (EVar "p") [ ( PCtor "Pair" [ PWild, PVar "b" ], EVar "b" ) ]
            , isTotal = True
            }
        |> addFunc
            { name = "Maybe.withDefault"
            , params = [ "d", "m" ]
            , body =
                ECase (EVar "m")
                    [ ( PCtor "Just" [ PVar "v" ], EVar "v" )
                    , ( PCtor "Nothing" [], EVar "d" )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Maybe.map"
            , params = [ "f", "m" ]
            , body =
                ECase (EVar "m")
                    [ ( PCtor "Just" [ PVar "v" ], ECtor "Just" [ EApp (EVar "f") (EVar "v") ] )
                    , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Maybe.andThen"
            , params = [ "f", "m" ]
            , body =
                ECase (EVar "m")
                    [ ( PCtor "Just" [ PVar "v" ], EApp (EVar "f") (EVar "v") )
                    , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Maybe.map2"
            , params = [ "f", "ma", "mb" ]
            , body =
                ECase (EVar "ma")
                    [ ( PCtor "Just" [ PVar "a" ]
                      , ECase (EVar "mb")
                            [ ( PCtor "Just" [ PVar "b" ], ECtor "Just" [ EApp (EApp (EVar "f") (EVar "a")) (EVar "b") ] )
                            , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                            ]
                      )
                    , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Maybe.map3"
            , params = [ "f", "ma", "mb", "mc" ]
            , body =
                ECase (EVar "ma")
                    [ ( PCtor "Just" [ PVar "a" ]
                      , ECase (EVar "mb")
                            [ ( PCtor "Just" [ PVar "b" ]
                              , ECase (EVar "mc")
                                    [ ( PCtor "Just" [ PVar "c" ]
                                      , ECtor "Just" [ EApp (EApp (EApp (EVar "f") (EVar "a")) (EVar "b")) (EVar "c") ]
                                      )
                                    , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                                    ]
                              )
                            , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                            ]
                      )
                    , ( PCtor "Nothing" [], ECtor "Nothing" [] )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.append"
            , params = [ "xs", "ys" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EVar "ys" )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , ECtor "::" [ EVar "h", EApp (EApp (EGlobal "List.append") (EVar "t")) (EVar "ys") ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.length"
            , params = [ "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EInt 0 )
                    , ( PCtor "::" [ PWild, PVar "t" ]
                      , EPrim PAdd [ EInt 1, EApp (EGlobal "List.length") (EVar "t") ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.map"
            , params = [ "f", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , ECtor "::"
                            [ EApp (EVar "f") (EVar "h")
                            , EApp (EApp (EGlobal "List.map") (EVar "f")) (EVar "t")
                            ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.foldl"
            , params = [ "f", "acc", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EVar "acc" )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EApp
                            (EApp
                                (EApp (EGlobal "List.foldl") (EVar "f"))
                                (EApp (EApp (EVar "f") (EVar "h")) (EVar "acc"))
                            )
                            (EVar "t")
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.filter"
            , params = [ "p", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EIf (EApp (EVar "p") (EVar "h"))
                            (ECtor "::" [ EVar "h", EApp (EApp (EGlobal "List.filter") (EVar "p")) (EVar "t") ])
                            (EApp (EApp (EGlobal "List.filter") (EVar "p")) (EVar "t"))
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.member"
            , params = [ "x", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EBool False )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EIf (EPrim PEq [ EVar "x", EVar "h" ])
                            (EBool True)
                            (EApp (EApp (EGlobal "List.member") (EVar "x")) (EVar "t"))
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.isEmpty"
            , params = [ "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EBool True )
                    , ( PCtor "::" [ PWild, PWild ], EBool False )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.reverse"
            , params = [ "xs" ]
            , body =
                EApp
                    (EApp
                        (EApp (EGlobal "List.foldl")
                            (ELam "h" (ELam "acc" (ECtor "::" [ EVar "h", EVar "acc" ])))
                        )
                        (ECtor "[]" [])
                    )
                    (EVar "xs")
            , isTotal = True
            }
        |> addFunc
            { name = "List.foldr"
            , params = [ "f", "acc", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EVar "acc" )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EApp (EApp (EVar "f") (EVar "h")) (EApp (EApp (EApp (EGlobal "List.foldr") (EVar "f")) (EVar "acc")) (EVar "t"))
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.all"
            , params = [ "p", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EBool True )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EPrim PAnd [ EApp (EVar "p") (EVar "h"), EApp (EApp (EGlobal "List.all") (EVar "p")) (EVar "t") ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.any"
            , params = [ "p", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], EBool False )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EPrim POr [ EApp (EVar "p") (EVar "h"), EApp (EApp (EGlobal "List.any") (EVar "p")) (EVar "t") ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.filterMap"
            , params = [ "f", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , ECase (EApp (EVar "f") (EVar "h"))
                            [ ( PCtor "Just" [ PVar "v" ]
                              , ECtor "::" [ EVar "v", EApp (EApp (EGlobal "List.filterMap") (EVar "f")) (EVar "t") ]
                              )
                            , ( PCtor "Nothing" []
                              , EApp (EApp (EGlobal "List.filterMap") (EVar "f")) (EVar "t")
                              )
                            ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.concatMap"
            , params = [ "f", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EApp (EApp (EGlobal "List.append") (EApp (EVar "f") (EVar "h")))
                            (EApp (EApp (EGlobal "List.concatMap") (EVar "f")) (EVar "t"))
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.head"
            , params = [ "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "Nothing" [] )
                    , ( PCtor "::" [ PVar "h", PWild ], ECtor "Just" [ EVar "h" ] )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.take"
            , params = [ "n", "xs" ]
            , body =
                EIf (EPrim PLe [ EVar "n", EInt 0 ])
                    (ECtor "[]" [])
                    (ECase (EVar "xs")
                        [ ( PCtor "[]" [], ECtor "[]" [] )
                        , ( PCtor "::" [ PVar "h", PVar "t" ]
                          , ECtor "::" [ EVar "h", EApp (EApp (EGlobal "List.take") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "t") ]
                          )
                        ]
                    )
            , isTotal = True
            }
        |> addFunc
            { name = "List.drop"
            , params = [ "n", "xs" ]
            , body =
                EIf (EPrim PLe [ EVar "n", EInt 0 ])
                    (EVar "xs")
                    (ECase (EVar "xs")
                        [ ( PCtor "[]" [], ECtor "[]" [] )
                        , ( PCtor "::" [ PWild, PVar "t" ]
                          , EApp (EApp (EGlobal "List.drop") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "t")
                          )
                        ]
                    )
            , isTotal = True
            }
        |> addFunc
            { name = "List.map2"
            , params = [ "f", "xs", "ys" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "x", PVar "xt" ]
                      , ECase (EVar "ys")
                            [ ( PCtor "[]" [], ECtor "[]" [] )
                            , ( PCtor "::" [ PVar "y", PVar "yt" ]
                              , ECtor "::"
                                    [ EApp (EApp (EVar "f") (EVar "x")) (EVar "y")
                                    , EApp (EApp (EApp (EGlobal "List.map2") (EVar "f")) (EVar "xt")) (EVar "yt")
                                    ]
                              )
                            ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "List.indexedMap"
            , params = [ "f", "xs" ]
            , body = EApp (EApp (EApp (EGlobal "$List.indexedMapFrom") (EVar "f")) (EInt 0)) (EVar "xs")
            , isTotal = True
            }
        |> addFunc
            { name = "$List.indexedMapFrom"
            , params = [ "f", "i", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , ECtor "::"
                            [ EApp (EApp (EVar "f") (EVar "i")) (EVar "h")
                            , EApp (EApp (EApp (EGlobal "$List.indexedMapFrom") (EVar "f")) (EPrim PAdd [ EVar "i", EInt 1 ])) (EVar "t")
                            ]
                      )
                    ]
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            False
            { name = "Set.toList"
            , params = [ "s" ]
            , body = EVar "s"
            , isTotal = True
            }
        |> addCollection "$Set"
            []
            True
            { name = "Set.singleton"
            , params = [ "k" ]
            , body = ECtor "::" [ EVar "k", ECtor "[]" [] ]
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            False
            { name = "Set.isEmpty"
            , params = [ "s" ]
            , body = EApp (EGlobal "List.isEmpty") (EVar "s")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            False
            { name = "Set.size"
            , params = [ "s" ]
            , body = EApp (EGlobal "List.length") (EVar "s")
            , isTotal = True
            }
        |> addCollection "$Set"
            []
            True
            { name = "Set.fromList"
            , params = [ "xs" ]
            , body =
                EApp
                    (EApp
                        (EApp (EGlobal "List.foldl") (ELam "x" (ELam "acc" (EApp (EApp (EGlobal "$Set.insert") (EVar "x")) (EVar "acc")))))
                        (ECtor "[]" [])
                    )
                    (EVar "xs")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "a", "b" ]
            True
            { name = "Set.diff"
            , params = [ "a", "b" ]
            , body =
                EApp
                    (EApp (EGlobal "List.filter")
                        (ELam "x" (EPrim PNot [ EApp (EApp (EGlobal "$Set.member") (EVar "x")) (EVar "b") ]))
                    )
                    (EVar "a")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "a", "b" ]
            True
            { name = "Set.intersect"
            , params = [ "a", "b" ]
            , body =
                EApp
                    (EApp (EGlobal "List.filter")
                        (ELam "x" (EApp (EApp (EGlobal "$Set.member") (EVar "x")) (EVar "b")))
                    )
                    (EVar "a")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            False
            { name = "Set.foldl"
            , params = [ "f", "acc", "s" ]
            , body = EApp (EApp (EApp (EGlobal "List.foldl") (EVar "f")) (EVar "acc")) (EVar "s")
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.values"
            , params = [ "d" ]
            , body =
                EApp
                    (EApp (EGlobal "List.map") (ELam "p" (EApp (EGlobal "Tuple.second") (EVar "p"))))
                    (EVar "d")
            , isTotal = True
            }
        |> addCollection "$Set"
            []
            True
            { name = "Set.empty"
            , params = []
            , body = ECtor "[]" []
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            False
            { name = "Set.member"
            , params = [ "k", "s" ]
            , body = EApp (EApp (EGlobal "List.member") (EVar "k")) (EVar "s")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            True
            { name = "Set.insert"
            , params = [ "k", "s" ]
            , body =
                ECase (EVar "s")
                    [ ( PCtor "[]" [], ECtor "::" [ EVar "k", EVar "s" ] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , EIf (EPrim PLt [ EVar "k", EVar "h" ])
                            (ECtor "::" [ EVar "k", EVar "s" ])
                            (EIf (EPrim PEq [ EVar "k", EVar "h" ])
                                (EVar "s")
                                (ECtor "::" [ EVar "h", EApp (EApp (EGlobal "$Set.insert") (EVar "k")) (EVar "t") ])
                            )
                      )
                    ]
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            True
            { name = "Set.remove"
            , params = [ "k", "s" ]
            , body =
                EApp
                    (EApp (EGlobal "List.filter")
                        (ELam "x" (EPrim PNeq [ EVar "x", EVar "k" ]))
                    )
                    (EVar "s")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "a", "b" ]
            True
            { name = "Set.union"
            , params = [ "a", "b" ]
            , body =
                EApp
                    (EApp (EApp (EGlobal "List.foldl") (ELam "x" (ELam "acc" (EApp (EApp (EGlobal "$Set.insert") (EVar "x")) (EVar "acc"))))) (EVar "b"))
                    (EVar "a")
            , isTotal = True
            }
        |> addCollection "$Dict"
            []
            True
            { name = "Dict.empty"
            , params = []
            , body = ECtor "[]" []
            , isTotal = True
            }
        |> addCollection "$Dict"
            []
            True
            { name = "Dict.singleton"
            , params = [ "k", "v" ]
            , body = ECtor "::" [ ECtor "Pair" [ EVar "k", EVar "v" ], ECtor "[]" [] ]
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.isEmpty"
            , params = [ "d" ]
            , body = EApp (EGlobal "List.isEmpty") (EVar "d")
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.toList"
            , params = [ "d" ]
            , body = EVar "d"
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.get"
            , params = [ "k", "d" ]
            , body =
                ECase (EVar "d")
                    [ ( PCtor "[]" [], ECtor "Nothing" [] )
                    , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ]
                      , EIf (EPrim PEq [ EVar "k", EVar "ek" ])
                            (ECtor "Just" [ EVar "ev" ])
                            (EApp (EApp (EGlobal "$Dict.get") (EVar "k")) (EVar "rest"))
                      )
                    ]
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            True
            { name = "Dict.insert"
            , params = [ "k", "v", "d" ]
            , body =
                let
                    entry =
                        ECtor "Pair" [ EVar "k", EVar "v" ]

                    prepend =
                        ECtor "::" [ entry, EVar "d" ]
                in
                ECase (EVar "d")
                    [ ( PCtor "[]" [], prepend )
                    , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ]
                      , EIf (EPrim PLt [ EVar "k", EVar "ek" ])
                            prepend
                            (EIf (EPrim PEq [ EVar "k", EVar "ek" ])
                                (ECtor "::" [ entry, EVar "rest" ])
                                (ECtor "::"
                                    [ ECtor "Pair" [ EVar "ek", EVar "ev" ]
                                    , EApp (EApp (EApp (EGlobal "$Dict.insert") (EVar "k")) (EVar "v")) (EVar "rest")
                                    ]
                                )
                            )
                      )
                    ]
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            True
            { name = "Dict.remove"
            , params = [ "k", "d" ]
            , body =
                ECase (EVar "d")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ]
                      , EIf (EPrim PEq [ EVar "k", EVar "ek" ])
                            (EApp (EApp (EGlobal "$Dict.remove") (EVar "k")) (EVar "rest"))
                            (ECtor "::"
                                [ ECtor "Pair" [ EVar "ek", EVar "ev" ]
                                , EApp (EApp (EGlobal "$Dict.remove") (EVar "k")) (EVar "rest")
                                ]
                            )
                      )
                    ]
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.member"
            , params = [ "k", "d" ]
            , body =
                ECase (EApp (EApp (EGlobal "$Dict.get") (EVar "k")) (EVar "d"))
                    [ ( PCtor "Just" [ PWild ], EBool True )
                    , ( PCtor "Nothing" [], EBool False )
                    ]
            , isTotal = True
            }
        |> addCollection "$Array"
            []
            True
            { name = "Array.empty"
            , params = []
            , body = ECtor "[]" []
            , isTotal = True
            }
        |> addCollection "$Array"
            [ "arr" ]
            False
            { name = "Array.length"
            , params = [ "arr" ]
            , body = EApp (EGlobal "List.length") (EVar "arr")
            , isTotal = True
            }
        |> addCollection "$Array"
            [ "arr" ]
            True
            { name = "Array.push"
            , params = [ "x", "arr" ]
            , body = EApp (EApp (EGlobal "List.append") (EVar "arr")) (ECtor "::" [ EVar "x", ECtor "[]" [] ])
            , isTotal = True
            }
        |> addCollection "$Array"
            [ "arr" ]
            True
            { name = "Array.map"
            , params = [ "f", "arr" ]
            , body = EApp (EApp (EGlobal "List.map") (EVar "f")) (EVar "arr")
            , isTotal = True
            }
        |> addCollection "$Array"
            [ "arr" ]
            False
            { name = "Array.get"
            , params = [ "i", "arr" ]
            , body =
                EIf (EPrim PLt [ EVar "i", EInt 0 ])
                    (ECtor "Nothing" [])
                    (ECase (EVar "arr")
                        [ ( PCtor "[]" [], ECtor "Nothing" [] )
                        , ( PCtor "::" [ PVar "h", PVar "t" ]
                          , EIf (EPrim PEq [ EVar "i", EInt 0 ])
                                (ECtor "Just" [ EVar "h" ])
                                (EApp (EApp (EGlobal "$Array.get") (EPrim PSub [ EVar "i", EInt 1 ])) (EVar "t"))
                          )
                        ]
                    )
            , isTotal = True
            }
        |> addCollection "$Dict"
            []
            True
            { name = "Dict.fromList"
            , params = [ "xs" ]
            , body =
                EApp
                    (EApp
                        (EApp (EGlobal "List.foldl")
                            (ELam "p" (ELam "d" (ECase (EVar "p") [ ( PCtor "Pair" [ PVar "k", PVar "v" ], EApp (EApp (EApp (EGlobal "$Dict.insert") (EVar "k")) (EVar "v")) (EVar "d") ) ])))
                        )
                        (ECtor "[]" [])
                    )
                    (EVar "xs")
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.keys"
            , params = [ "d" ]
            , body = EApp (EApp (EGlobal "List.map") (EGlobal "Tuple.first")) (EVar "d")
            , isTotal = True
            }
        |> addCollection "$Dict"
            [ "d" ]
            False
            { name = "Dict.size"
            , params = [ "d" ]
            , body = EApp (EGlobal "List.length") (EVar "d")
            , isTotal = True
            }
        |> addCollection "$Set"
            [ "s" ]
            True
            { name = "Set.filter"
            , params = [ "f", "s" ]
            , body = EApp (EApp (EGlobal "List.filter") (EVar "f")) (EVar "s")
            , isTotal = True
            }


{-| In call-by-value Elm, literals, lambdas, constructors of values, records of
values, under-applied known functions of values, and bound variables (which
always stand for values) are values.
Top-level 0-arg constants in `prog.funcs` are NOT treated as values until unfolded.
-}
isValue : Program -> Expr -> Bool
isValue prog expr =
    case expr of
        EVar name ->
            variable name

        EGlobal name ->
            case Dict.get name prog.funcs of
                Just f ->
                    not (List.isEmpty f.params)

                Nothing ->
                    False

        EInt _ ->
            True

        EBool _ ->
            True

        EString _ ->
            True

        EChar _ ->
            True

        EUnit ->
            True

        ELam _ _ ->
            True

        ECtor "::" [ h, t ] ->
            if isValue prog h then
                isValue prog t

            else
                False

        ECtor _ args ->
            List.all (\a -> isValue prog a) args

        ERecord fields ->
            fieldNamesUnique fields && List.all (\( _, v ) -> isValue prog v) fields

        EApp fn arg ->
            isValue prog fn && isValue prog arg && isUnderApplied prog expr

        _ ->
            False


isUnderApplied : Program -> Expr -> Bool
isUnderApplied prog expr =
    let
        ( head, args ) =
            unrollApp expr
    in
    case head of
        EGlobal fname ->
            case Dict.get fname prog.funcs of
                Just f ->
                    List.length args < List.length f.params

                Nothing ->
                    False

        _ ->
            False


{-| Conservative check that an expression is guaranteed to evaluate to a value
without diverging: literals, bound variables, total lambdas, constructors /
records / primitives / conditionals / cases of total expressions, and calls to
`isTotal == True` functions (with total callbacks for higher-order prelude ops).
Rejects calls to non-total functions (`loop 0`), diverging lambdas, and
higher-order calls with unknown function variables.
-}
isTotalExpr : Program -> Expr -> Bool
isTotalExpr prog expr =
    defined prog Nothing expr


{-| A recursive edge may be assumed total only inside the dependency check
for the very declaration whose descent is being proved. Every other edge
must already have been admitted.
-}
dependenciesTotal : Program -> FuncDecl -> Bool
dependenciesTotal prog fn =
    Set.isEmpty (Set.diff (Set.filter variable (freeVars fn.body)) (Set.fromList fn.params))
        && defined prog (Just fn.name) fn.body


defined : Program -> Maybe String -> Expr -> Bool
defined prog recursive expr =
    let
        go =
            defined prog recursive

        known name =
            case Dict.get name prog.funcs of
                Just f ->
                    f.isTotal || recursive == Just name

                Nothing ->
                    False
    in
    case expr of
        EInt n ->
            isSafeInt n

        EVar name ->
            variable name

        EGlobal name ->
            known name

        ELam _ body ->
            go body

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            List.all go items && go tail

        ECtor _ args ->
            List.all go args

        ERecord fields ->
            fieldNamesUnique fields && List.all (Tuple.second >> go) fields

        EAccess rec _ ->
            go rec

        EUpdate rec fields ->
            fieldNamesUnique fields && go rec && List.all (Tuple.second >> go) fields

        ELet _ _ rhs body ->
            go rhs && go body

        EIf c t f ->
            go c && go t && go f

        ECase scrut arms ->
            go scrut && List.all (Tuple.second >> go) arms

        EPrim PModBy [ EInt modulus, value ] ->
            modulus /= 0 && isSafeInt modulus && go value

        EPrim PModBy _ ->
            False

        EPrim op args ->
            List.all go args
                && (not (List.member op [ PAdd, PSub, PMul, PNeg ] && List.all isIntLiteral args)
                        || evalPrim op args
                        /= Nothing
                   )

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollApp expr
            in
            case head of
                EGlobal name ->
                    case Dict.get name prog.funcs of
                        Nothing ->
                            False

                        Just decl ->
                            (known name || onDomain name args)
                                && List.length args
                                <= List.length decl.params
                                && List.all go args
                                && (case ( callbackArity name, args ) of
                                        ( Just arity, callback :: _ ) ->
                                            totalCallback prog arity callback

                                        _ ->
                                            True
                                   )

                ELam _ _ ->
                    totalCallback prog (List.length args) head && List.all go args

                _ ->
                    False

        _ ->
            True


{-| The modulus is supplied before the dividend in every calling
convention, including a partially applied callback.
-}
onDomain : String -> List Expr -> Bool
onDomain name args =
    case ( name, args ) of
        ( "Basics.modBy", (EInt modulus) :: _ ) ->
            modulus /= 0 && isSafeInt modulus

        _ ->
            False


{-| Count work before expanding an implicit substitution. A cons spine
is traversed iteratively and does not consume expression nesting depth.
-}
withinTermBudget : Expr -> Bool
withinTermBudget expr =
    let
        visit depth remaining e =
            if remaining <= 0 || depth <= 0 then
                0

            else
                let
                    next =
                        visit (depth - 1)

                    left =
                        remaining - 1

                    many nodes =
                        List.foldl (\node budget -> next budget node) left nodes
                in
                case e of
                    ECtor "::" [ _, _ ] ->
                        let
                            ( items, tail ) =
                                listSpine e
                        in
                        next (many items) tail

                    ECtor _ args ->
                        many args

                    EPrim _ args ->
                        many args

                    ERecord fields ->
                        many (List.map Tuple.second fields)

                    EAccess base _ ->
                        next left base

                    EUpdate base fields ->
                        many (base :: List.map Tuple.second fields)

                    ELam _ body ->
                        next left body

                    EApp fn arg ->
                        next (next left fn) arg

                    ELet _ _ rhs body ->
                        next (next left rhs) body

                    EIf c a b ->
                        next (next (next left c) a) b

                    ECase value arms ->
                        many (value :: List.map Tuple.second arms)

                    _ ->
                        left
    in
    visit 512 65536 expr > 0


{-| Symbolic +, - and \* denote exact integers. When a specialization
makes an operation concrete, require a safe embedding for every
intermediate value, including when the arguments need reduction.
-}
safeArithmetic : Program -> Expr -> Bool
safeArithmetic prog expr =
    let
        safe =
            safeArithmetic prog

        concrete fuel e =
            case e of
                EInt n ->
                    isSafeInt n

                _ ->
                    if fuel <= 0 || not (withinTermBudget e) then
                        False

                    else
                        case stepRaw prog e of
                            Just next ->
                                concrete (fuel - 1) next

                            Nothing ->
                                False
    in
    case expr of
        EInt n ->
            isSafeInt n

        EPrim op args ->
            List.all safe args
                && (not (List.member op [ PAdd, PSub, PMul, PNeg ])
                        || (if List.all isIntLiteral args then
                                evalPrim op args /= Nothing

                            else if Set.isEmpty (Set.filter variable (freeVars expr)) && List.all (isTotalExpr prog) args then
                                concrete 65536 expr

                            else
                                True
                           )
                   )

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            List.all safe items && safe tail

        ECtor _ args ->
            List.all safe args

        ERecord fields ->
            List.all (Tuple.second >> safe) fields

        EAccess base _ ->
            safe base

        EUpdate base fields ->
            safe base && List.all (Tuple.second >> safe) fields

        ELam _ body ->
            safe body

        EApp fn arg ->
            safe fn && safe arg

        ELet _ _ value body ->
            safe value && safe body

        EIf (EBool test) a b ->
            if test then
                safe a

            else
                safe b

        EIf c a b ->
            safe c && safe a && safe b

        ECase value arms ->
            safe value && List.all (Tuple.second >> safe) arms

        _ ->
            True


isIntLiteral : Expr -> Bool
isIntLiteral expr =
    case expr of
        EInt _ ->
            True

        _ ->
            False


callbackArity : String -> Maybe Int
callbackArity fn =
    let
        name =
            if String.startsWith "$" fn then
                String.dropLeft 1 fn

            else
                fn
    in
    if List.member name [ "List.map", "Set.filter", "Array.map", "List.filter", "List.all", "List.any", "List.filterMap", "List.concatMap", "Maybe.map", "Maybe.andThen" ] then
        Just 1

    else if List.member name [ "List.foldl", "List.foldr", "List.map2", "List.indexedMap", "List.indexedMapFrom", "Maybe.map2", "Set.foldl" ] then
        Just 2

    else if name == "Maybe.map3" then
        Just 3

    else
        Nothing


totalCallback : Program -> Int -> Expr -> Bool
totalCallback prog arity expr =
    case expr of
        ELam _ body ->
            if arity == 1 then
                isTotalExpr prog body

            else
                totalCallback prog (arity - 1) body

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

                        _ ->
                            False

                _ ->
                    False


{-| Collect free variables in an expression.
-}
freeVars : Expr -> Set String
freeVars expr =
    case expr of
        EVar x ->
            Set.singleton x

        EGlobal name ->
            Set.singleton name

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            List.foldl (\a acc -> Set.union (freeVars a) acc) (freeVars tail) items

        EInt _ ->
            Set.empty

        EBool _ ->
            Set.empty

        EString _ ->
            Set.empty

        EChar _ ->
            Set.empty

        EUnit ->
            Set.empty

        ECtor _ args ->
            List.foldl (\a acc -> Set.union (freeVars a) acc) Set.empty args

        ERecord fields ->
            List.foldl (\( _, v ) acc -> Set.union (freeVars v) acc) Set.empty fields

        EAccess rec _ ->
            freeVars rec

        EUpdate rec fields ->
            List.foldl (\( _, v ) acc -> Set.union (freeVars v) acc) (freeVars rec) fields

        ELam x body ->
            Set.remove x (freeVars body)

        EApp f a ->
            Set.union (freeVars f) (freeVars a)

        ELet x _ rhs body ->
            Set.union (freeVars rhs) (Set.remove x (freeVars body))

        EIf c t f ->
            Set.union (freeVars c) (Set.union (freeVars t) (freeVars f))

        ECase scrut arms ->
            List.foldl
                (\( pat, body ) acc ->
                    Set.union acc (Set.diff (freeVars body) (patternVars pat))
                )
                (freeVars scrut)
                arms

        EPrim _ args ->
            List.foldl (\a acc -> Set.union (freeVars a) acc) Set.empty args


patternVars : Pattern -> Set String
patternVars pat =
    case pat of
        PWild ->
            Set.empty

        PVar x ->
            Set.singleton x

        PRecord names ->
            Set.fromList (List.map Tuple.second names)

        PInt _ ->
            Set.empty

        PBool _ ->
            Set.empty

        PString _ ->
            Set.empty

        PChar _ ->
            Set.empty

        PUnit ->
            Set.empty

        PCtor _ pats ->
            List.foldl (\p acc -> Set.union (patternVars p) acc) Set.empty pats

        PAs inner x ->
            Set.insert x (patternVars inner)


freshName : Set String -> String -> String
freshName avoid base =
    if Set.member base avoid then
        freshName avoid (base ++ "_")

    else
        base


{-| Capture-avoiding substitution `subst target replacement expr`,
implemented as single-pass simultaneous `substEnv` so it is both fast and
strictly structurally recursive on `expr`.
-}
subst : String -> Expr -> Expr -> Expr
subst target replacement expr =
    substEnv (Dict.singleton target replacement) expr


substEnv : Dict String Expr -> Expr -> Expr
substEnv env expr =
    case expr of
        EVar x ->
            Dict.get x env |> Maybe.withDefault expr

        EGlobal _ ->
            expr

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            listFrom (List.map (substEnv env) items) (substEnv env tail)

        EInt _ ->
            expr

        EBool _ ->
            expr

        EString _ ->
            expr

        EChar _ ->
            expr

        EUnit ->
            expr

        ECtor c args ->
            ECtor c (List.map (\a -> substEnv env a) args)

        ERecord fields ->
            ERecord (List.map (\( k, v ) -> ( k, substEnv env v )) fields)

        EAccess rec field ->
            EAccess (substEnv env rec) field

        EUpdate rec fields ->
            EUpdate
                (substEnv env rec)
                (List.map (\( k, v ) -> ( k, substEnv env v )) fields)

        ELam x body ->
            let
                envWithout =
                    Dict.remove x env
            in
            if Dict.isEmpty envWithout then
                expr

            else
                let
                    envFree =
                        Dict.values envWithout
                            |> List.foldl (\v acc -> Set.union (freeVars v) acc) Set.empty
                in
                if Set.member x envFree then
                    let
                        avoid =
                            Set.union envFree (freeVars body) |> Set.insert x

                        fresh =
                            freshName avoid x
                    in
                    ELam fresh (substEnv (Dict.insert x (EVar fresh) envWithout) body)

                else
                    ELam x (substEnv envWithout body)

        EApp f a ->
            EApp (substEnv env f) (substEnv env a)

        ELet x signature rhs body ->
            let
                rhs2 =
                    substEnv env rhs

                envWithout =
                    Dict.remove x env
            in
            if Dict.isEmpty envWithout then
                ELet x signature rhs2 body

            else
                let
                    envFree =
                        Dict.values envWithout
                            |> List.foldl (\v acc -> Set.union (freeVars v) acc) Set.empty
                in
                if Set.member x envFree then
                    let
                        avoid =
                            Set.union envFree (freeVars body) |> Set.insert x

                        fresh =
                            freshName avoid x
                    in
                    ELet fresh signature rhs2 (substEnv (Dict.insert x (EVar fresh) envWithout) body)

                else
                    ELet x signature rhs2 (substEnv envWithout body)

        EIf c t f ->
            EIf (substEnv env c) (substEnv env t) (substEnv env f)

        ECase scrut arms ->
            ECase
                (substEnv env scrut)
                (List.map
                    (\( pat, body ) ->
                        let
                            bound =
                                patternVars pat

                            envWithout =
                                Set.foldl Dict.remove env bound
                        in
                        if Dict.isEmpty envWithout then
                            ( pat, body )

                        else
                            let
                                envFree =
                                    Dict.values envWithout
                                        |> List.foldl (\v acc -> Set.union (freeVars v) acc) Set.empty

                                conflicts =
                                    Set.intersect bound envFree
                            in
                            if Set.isEmpty conflicts then
                                ( pat, substEnv envWithout body )

                            else
                                let
                                    avoid =
                                        Set.union envFree (Set.union (freeVars body) bound)

                                    ( pat2, env2, _ ) =
                                        Set.foldl
                                            (\old ( pAcc, eAcc, av ) ->
                                                let
                                                    fresh =
                                                        freshName av old
                                                in
                                                ( renamePattern old fresh pAcc
                                                , Dict.insert old (EVar fresh) eAcc
                                                , Set.insert fresh av
                                                )
                                            )
                                            ( pat, envWithout, avoid )
                                            conflicts
                                in
                                ( pat2, substEnv env2 body )
                    )
                    arms
                )

        EPrim op args ->
            EPrim op (List.map (\a -> substEnv env a) args)


renamePattern : String -> String -> Pattern -> Pattern
renamePattern old new pat =
    case pat of
        PWild ->
            PWild

        PVar x ->
            if x == old then
                PVar new

            else
                pat

        PCtor c pats ->
            PCtor c (List.map (renamePattern old new) pats)

        PRecord fields ->
            PRecord
                (List.map
                    (\( field, name ) ->
                        ( field
                        , if name == old then
                            new

                          else
                            name
                        )
                    )
                    fields
                )

        PAs inner x ->
            PAs (renamePattern old new inner)
                (if x == old then
                    new

                 else
                    x
                )

        _ ->
            pat


{-| Match a concrete/constructor value against a pattern.
Returns `Nothing` if the pattern definitely does NOT match OR if the scrutinee
is an uninstantiated variable that cannot decide a constructor/literal pattern.
-}
matchPattern : Pattern -> Expr -> Maybe (List ( String, Expr ))
matchPattern pat val =
    case ( pat, val ) of
        ( PWild, _ ) ->
            Just []

        ( PVar x, _ ) ->
            Just [ ( x, val ) ]

        ( PRecord fields, _ ) ->
            Just (List.map (\( field, name ) -> ( name, EAccess val field )) fields)

        ( PAs inner x, _ ) ->
            matchPattern inner val |> Maybe.map (\bs -> ( x, val ) :: bs)

        ( PInt a, EInt b ) ->
            if a == b then
                Just []

            else
                Nothing

        ( PBool a, EBool b ) ->
            if a == b then
                Just []

            else
                Nothing

        ( PString a, EString b ) ->
            if a == b then
                Just []

            else
                Nothing

        ( PChar a, EChar b ) ->
            if a == b then
                Just []

            else
                Nothing

        ( PUnit, EUnit ) ->
            Just []

        ( PCtor c1 pats, ECtor c2 args ) ->
            if c1 == c2 && List.length pats == List.length args then
                List.map2 (\p a -> matchPattern p a) pats args
                    |> List.foldr
                        (\m acc ->
                            Maybe.map2 (++) m acc
                        )
                        (Just [])

            else
                Nothing

        _ ->
            Nothing


{-| True if two expressions definitely cannot match a pattern (definite mismatch),
versus being blocked on a free variable (unknown).
-}
patternDefiniteMismatch : Pattern -> Expr -> Bool
patternDefiniteMismatch pat val =
    case ( pat, val ) of
        ( PWild, _ ) ->
            False

        ( PVar _, _ ) ->
            False

        ( PAs inner _, _ ) ->
            patternDefiniteMismatch inner val

        ( PInt a, EInt b ) ->
            a /= b

        ( PBool a, EBool b ) ->
            a /= b

        ( PString a, EString b ) ->
            a /= b

        ( PChar a, EChar b ) ->
            a /= b

        ( PUnit, EUnit ) ->
            False

        ( PCtor c1 pats, ECtor c2 args ) ->
            if c1 /= c2 || List.length pats /= List.length args then
                True

            else
                List.any identity (List.map2 patternDefiniteMismatch pats args)

        _ ->
            False


{-| True if two values have definitely distinct constructors or literal values.
-}
headsDistinct : Expr -> Expr -> Bool
headsDistinct a b =
    case ( a, b ) of
        ( EInt x, EInt y ) ->
            x /= y

        ( EBool x, EBool y ) ->
            x /= y

        ( EString x, EString y ) ->
            x /= y

        ( EChar x, EChar y ) ->
            x /= y

        ( ECtor c1 _, ECtor c2 _ ) ->
            c1 /= c2

        _ ->
            False


{-| One small-step CBV reduction allowing ANY function in `prog.funcs` to unfold
(used for relational `Evaluates`, where diverging functions never reach a value).
-}
stepRaw : Program -> Expr -> Maybe Expr
stepRaw prog expr =
    stepCore True prog expr


{-| One small-step CBV reduction unfolding ONLY total functions (`isTotal == True`).
Sound for propositional equality (`FEq`) and `Check.reduce`.
-}
stepTotal : Program -> Expr -> Maybe Expr
stepTotal prog expr =
    stepCore False prog expr


type Progress a
    = Advanced (List a)
    | Blocked
    | Ready


{-| Inspect the strict prefix once. In particular, a blocked element is
not evidence that evaluation has finished.
-}
advance : (a -> Expr) -> (a -> Expr -> a) -> (Expr -> Maybe Expr) -> (Expr -> Bool) -> List a -> Progress a
advance get put reduce ready items =
    let
        walk rev rest =
            case rest of
                [] ->
                    Ready

                item :: tail ->
                    case reduce (get item) of
                        Just next ->
                            Advanced (List.reverse rev ++ (put item next :: tail))

                        Nothing ->
                            if ready (get item) then
                                walk (item :: rev) tail

                            else
                                Blocked
    in
    walk [] items


stepCore : Bool -> Program -> Expr -> Maybe Expr
stepCore allowNonTotal prog expr =
    let
        canPass e =
            isValue prog e || (not allowNonTotal && isTotalExpr prog e)

        advanceArgs =
            advance identity (\_ v -> v) (stepCore allowNonTotal prog) canPass

        advanceFields =
            advance Tuple.second (\( k, _ ) v -> ( k, v )) (stepCore allowNonTotal prog) canPass
    in
    case expr of
        EVar _ ->
            Nothing

        EGlobal name ->
            case Dict.get name prog.funcs of
                Just f ->
                    if List.isEmpty f.params && (allowNonTotal || f.isTotal) then
                        Just f.body

                    else
                        Nothing

                Nothing ->
                    Nothing

        EInt _ ->
            Nothing

        EBool _ ->
            Nothing

        EString _ ->
            Nothing

        EChar _ ->
            Nothing

        EUnit ->
            Nothing

        ELam _ _ ->
            Nothing

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            case advanceArgs items of
                Advanced next ->
                    Just (listFrom next tail)

                Ready ->
                    stepCore allowNonTotal prog tail |> Maybe.map (listFrom items)

                Blocked ->
                    Nothing

        ECtor c args ->
            case advanceArgs args of
                Advanced next ->
                    Just (ECtor c next)

                _ ->
                    Nothing

        ERecord fields ->
            case advanceFields fields of
                Advanced next ->
                    Just (ERecord next)

                Ready ->
                    if allowNonTotal then
                        Nothing

                    else
                        let
                            sorted =
                                List.sortBy Tuple.first fields
                        in
                        if sorted == fields then
                            Nothing

                        else
                            Just (ERecord sorted)

                Blocked ->
                    Nothing

        EAccess rec field ->
            case stepCore allowNonTotal prog rec of
                Just r ->
                    Just (EAccess r field)

                Nothing ->
                    if canPass rec then
                        case rec of
                            ERecord fields ->
                                lookupField field fields

                            _ ->
                                Nothing

                    else
                        Nothing

        EUpdate rec fields ->
            case stepCore allowNonTotal prog rec of
                Just r ->
                    Just (EUpdate r fields)

                Nothing ->
                    if not (canPass rec) then
                        Nothing

                    else
                        case advanceFields fields of
                            Advanced next ->
                                Just (EUpdate rec next)

                            Ready ->
                                case rec of
                                    ERecord orig ->
                                        Just (ERecord (applyRecordUpdates orig fields))

                                    _ ->
                                        Nothing

                            Blocked ->
                                Nothing

        ELet x signature rhs body ->
            case stepCore allowNonTotal prog rhs of
                Just r ->
                    Just (ELet x signature r body)

                Nothing ->
                    if canPass rhs then
                        Just (subst x rhs body)

                    else
                        Nothing

        EIf cond t f ->
            case cond of
                EBool True ->
                    Just t

                EBool False ->
                    Just f

                _ ->
                    stepCore allowNonTotal prog cond |> Maybe.map (\c2 -> EIf c2 t f)

        ECase scrut arms ->
            case stepCore allowNonTotal prog scrut of
                Just s2 ->
                    Just (ECase s2 arms)

                Nothing ->
                    if canPass scrut then
                        matchArms scrut arms

                    else
                        Nothing

        EPrim op args ->
            case ( op, args ) of
                ( PAnd, [ a, b ] ) ->
                    case a of
                        EBool False ->
                            Just (EBool False)

                        EBool True ->
                            Just b

                        _ ->
                            stepCore allowNonTotal prog a |> Maybe.map (\a2 -> EPrim PAnd [ a2, b ])

                ( POr, [ a, b ] ) ->
                    case a of
                        EBool True ->
                            Just (EBool True)

                        EBool False ->
                            Just b

                        _ ->
                            stepCore allowNonTotal prog a |> Maybe.map (\a2 -> EPrim POr [ a2, b ])

                _ ->
                    case advanceArgs args of
                        Advanced next ->
                            Just (EPrim op next)

                        Ready ->
                            evalPrim op args

                        Blocked ->
                            Nothing

        EApp fn arg ->
            case stepCore allowNonTotal prog fn of
                Just fn2 ->
                    Just (EApp fn2 arg)

                Nothing ->
                    if not (canPass fn) then
                        Nothing

                    else
                        case stepCore allowNonTotal prog arg of
                            Just arg2 ->
                                Just (EApp fn arg2)

                            Nothing ->
                                if not (canPass arg) then
                                    Nothing

                                else
                                    case fn of
                                        ELam x body ->
                                            Just (subst x arg body)

                                        _ ->
                                            let
                                                ( head, allArgs ) =
                                                    unrollApp expr
                                            in
                                            case head of
                                                EGlobal fname ->
                                                    case Dict.get fname prog.funcs of
                                                        Just f ->
                                                            let
                                                                arity =
                                                                    List.length f.params
                                                            in
                                                            if arity > 0 && List.length allArgs == arity && (allowNonTotal || f.isTotal || onDomain fname allArgs) && List.all canPass allArgs then
                                                                let
                                                                    unfolded =
                                                                        applyBindings (List.map2 Tuple.pair f.params allArgs) f.body

                                                                    isSelfRec =
                                                                        Set.member fname (freeVars f.body)

                                                                    immediatelyStuckCase =
                                                                        case unfolded of
                                                                            ECase scrut arms ->
                                                                                matchArms scrut arms == Nothing && isValue prog scrut

                                                                            _ ->
                                                                                False
                                                                in
                                                                if not allowNonTotal && isSelfRec && immediatelyStuckCase then
                                                                    Nothing

                                                                else
                                                                    Just unfolded

                                                            else
                                                                Nothing

                                                        Nothing ->
                                                            Nothing

                                                _ ->
                                                    Nothing


unrollApp : Expr -> ( Expr, List Expr )
unrollApp expr =
    let
        go e acc =
            case e of
                EApp f a ->
                    go f (a :: acc)

                _ ->
                    ( e, acc )
    in
    go expr []


substMany : List ( String, Expr ) -> Expr -> Expr
substMany =
    applyBindings


applyBindings : List ( String, Expr ) -> Expr -> Expr
applyBindings bindings body =
    substEnv (Dict.fromList bindings) body


lookupField : String -> List ( String, Expr ) -> Maybe Expr
lookupField key fields =
    case fields of
        [] ->
            Nothing

        ( k, v ) :: rest ->
            if k == key then
                Just v

            else
                lookupField key rest


applyRecordUpdates : List ( String, Expr ) -> List ( String, Expr ) -> List ( String, Expr )
applyRecordUpdates orig updates =
    List.map
        (\( k, v ) ->
            case lookupField k updates of
                Just v2 ->
                    ( k, v2 )

                Nothing ->
                    ( k, v )
        )
        orig


matchArms : Expr -> List ( Pattern, Expr ) -> Maybe Expr
matchArms scrut arms =
    case arms of
        [] ->
            Nothing

        ( pat, body ) :: rest ->
            case matchPattern pat scrut of
                Just bindings ->
                    Just (applyBindings bindings body)

                Nothing ->
                    if patternDefiniteMismatch pat scrut then
                        matchArms scrut rest

                    else
                        -- Blocked on symbolic variable; cannot skip this arm soundly.
                        Nothing


evalPrim : PrimOp -> List Expr -> Maybe Expr
evalPrim op args =
    case ( op, args ) of
        ( PAdd, [ EInt a, EInt b ] ) ->
            if isSafeInt a && isSafeInt b && isSafeInt (a + b) then
                Just (EInt (a + b))

            else
                Nothing

        ( PSub, [ EInt a, EInt b ] ) ->
            if isSafeInt a && isSafeInt b && isSafeInt (a - b) then
                Just (EInt (a - b))

            else
                Nothing

        ( PMul, [ EInt a, EInt b ] ) ->
            if isSafeInt a && isSafeInt b && isSafeInt (a * b) then
                Just (EInt (a * b))

            else
                Nothing

        ( PIntDiv, [ EInt a, EInt b ] ) ->
            if isSafeInt a && isSafeInt b then
                Just (EInt (a // b))

            else
                Nothing

        ( PModBy, [ EInt a, EInt b ] ) ->
            if isSafeInt a && isSafeInt b && a /= 0 then
                Just (EInt (modBy a b))

            else
                Nothing

        ( PNeg, [ EInt a ] ) ->
            if isSafeInt a && isSafeInt (negate a) then
                Just (EInt (negate a))

            else
                Nothing

        ( PEq, [ a, b ] ) ->
            evalStructEq a b |> Maybe.map EBool

        ( PNeq, [ a, b ] ) ->
            evalStructEq a b |> Maybe.map (not >> EBool)

        ( PLt, [ a, b ] ) ->
            compareGround a b |> Maybe.map (\order -> EBool (order == LT))

        ( PLe, [ a, b ] ) ->
            compareGround a b |> Maybe.map (\order -> EBool (order /= GT))

        ( PGt, [ a, b ] ) ->
            compareGround a b |> Maybe.map (\order -> EBool (order == GT))

        ( PGe, [ a, b ] ) ->
            compareGround a b |> Maybe.map (\order -> EBool (order /= LT))

        ( PNot, [ EBool b ] ) ->
            Just (EBool (not b))

        ( PAppend, [ EString a, EString b ] ) ->
            Just (EString (a ++ b))

        ( PAppend, [ ECtor "[]" [], ys ] ) ->
            Just ys

        ( PAppend, [ ECtor "::" [ h, t ], ys ] ) ->
            Just (ECtor "::" [ h, EPrim PAppend [ t, ys ] ])

        ( PStrLen, [ EString s ] ) ->
            Just (EInt (String.length s))

        _ ->
            Nothing


compareGround : Expr -> Expr -> Maybe Order
compareGround a b =
    case ( a, b ) of
        ( EInt x, EInt y ) ->
            Just (compare x y)

        ( EChar x, EChar y ) ->
            Just (compare x y)

        ( EString x, EString y ) ->
            Just (compare x y)

        ( ECtor "[]" [], ECtor "[]" [] ) ->
            Just EQ

        ( ECtor "[]" [], ECtor "::" _ ) ->
            Just LT

        ( ECtor "::" _, ECtor "[]" [] ) ->
            Just GT

        ( ECtor "::" [ x, xs ], ECtor "::" [ y, ys ] ) ->
            case compareGround x y of
                Just EQ ->
                    compareGround xs ys

                order ->
                    order

        ( ECtor c xs, ECtor d ys ) ->
            if c == d && List.member c [ "Pair", "Triple" ] then
                compareItems xs ys

            else
                Nothing

        _ ->
            Nothing


compareItems : List Expr -> List Expr -> Maybe Order
compareItems xs ys =
    case ( xs, ys ) of
        ( [], [] ) ->
            Just EQ

        ( x :: xt, y :: yt ) ->
            case compareGround x y of
                Just EQ ->
                    compareItems xt yt

                order ->
                    order

        _ ->
            Nothing


{-| Stop at the first undecidable comparison. A later difference must
never turn an earlier function comparison into a successful reduction.
-}
evalStructEq : Expr -> Expr -> Maybe Bool
evalStructEq a b =
    case ( a, b ) of
        ( EInt x, EInt y ) ->
            Just (x == y)

        ( EBool x, EBool y ) ->
            Just (x == y)

        ( EString x, EString y ) ->
            Just (x == y)

        ( EChar x, EChar y ) ->
            Just (x == y)

        ( EUnit, EUnit ) ->
            Just True

        ( ECtor "::" [ x, xs ], ECtor "::" [ y, ys ] ) ->
            case evalStructEq x y of
                Just True ->
                    evalStructEq xs ys

                result ->
                    result

        ( ECtor c xs, ECtor d ys ) ->
            if c == d then
                equalItems xs ys

            else
                Just False

        ( ERecord xs, ERecord ys ) ->
            let
                left =
                    List.sortBy Tuple.first xs

                right =
                    List.sortBy Tuple.first ys
            in
            if fieldNamesUnique xs && fieldNamesUnique ys && List.map Tuple.first left == List.map Tuple.first right then
                equalItems (List.map Tuple.second left) (List.map Tuple.second right)

            else
                Nothing

        _ ->
            Nothing


equalItems : List Expr -> List Expr -> Maybe Bool
equalItems xs ys =
    case ( xs, ys ) of
        ( [], [] ) ->
            Just True

        ( x :: xt, y :: yt ) ->
            case evalStructEq x y of
                Just True ->
                    equalItems xt yt

                result ->
                    result

        _ ->
            Nothing


{-| Conservative structural termination check for a function declaration:
no mutual recursion cycle through other functions in `prog.funcs`, and either
the function is non-recursive (never calls itself), OR there exists a parameter
`p` such that every recursive self-call passes a strict structural subterm
variable extracted from `p` via `case` pattern matching on an ADT constructor
with a recursive field.
-}
hasMutualCycle : Program -> FuncDecl -> Bool
hasMutualCycle prog func =
    let
        visit pending visited =
            case pending of
                [] ->
                    False

                name :: rest ->
                    if name == func.name then
                        True

                    else if Set.member name visited then
                        visit rest visited

                    else
                        case Dict.get name prog.funcs of
                            Nothing ->
                                visit rest (Set.insert name visited)

                            Just decl ->
                                visit (Set.toList (directCallees prog decl.body) ++ rest) (Set.insert name visited)
    in
    visit (Set.toList (Set.remove func.name (directCallees prog func.body))) Set.empty


isStructurallyTerminating : Program -> FuncDecl -> Bool
isStructurallyTerminating prog func =
    dependenciesTotal prog func && not (hasMutualCycle prog func) && recursionDescends prog func


recursionDescends : Program -> FuncDecl -> Bool
recursionDescends prog func =
    if not (Set.member func.name (freeVars func.body)) then
        True

    else
        List.indexedMap Tuple.pair func.params
            |> List.any (\( idx, param ) -> allCallsDescendOn prog func.name idx param Set.empty func.body)


{-| Admit a function declaration into `prog`, setting `isTotal = True` ONLY if
`isStructurallyTerminating` succeeds on the resulting program.
-}
admitStructural : FuncDecl -> Program -> Program
admitStructural decl prog =
    let
        tentative =
            addFunc { decl | isTotal = False } prog

        total =
            isStructurallyTerminating tentative decl
    in
    addFunc { decl | isTotal = total } prog


directCallees : Program -> Expr -> Set String
directCallees prog expr =
    Set.filter (\v -> Dict.member v prog.funcs) (freeVars expr)


allCallsDescendOn : Program -> String -> Int -> String -> Set String -> Expr -> Bool
allCallsDescendOn prog target paramIdx paramName smaller expr =
    let
        check =
            allCallsDescendOn prog target paramIdx paramName smaller

        -- Elements iterated out of a smaller container (`List T`, `List (a, T)`) are also strict subterms!
        checkHOIterator fnArg collArg extraArgs =
            let
                collIsSmaller =
                    case collArg of
                        EVar c ->
                            Set.member c smaller

                        _ ->
                            False
            in
            if collIsSmaller then
                let
                    fnOk =
                        case fnArg of
                            ELam elemVar body ->
                                elemVar /= paramName && allCallsDescendOn prog target paramIdx paramName (Set.insert elemVar smaller) body

                            _ ->
                                -- Partially applied self-call like `List.all (isValue prog) args`
                                let
                                    ( fHead, fArgs ) =
                                        unrollApp fnArg
                                in
                                case fHead of
                                    EGlobal name ->
                                        if name == target && List.length fArgs == paramIdx then
                                            List.all check fArgs

                                        else
                                            check fnArg

                                    _ ->
                                        check fnArg
                in
                fnOk && List.all check extraArgs

            else
                check fnArg && check collArg && List.all check extraArgs
    in
    case expr of
        EGlobal name ->
            -- Bare unapplied self-reference cannot be checked for descent
            name /= target

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            List.all check items && check tail

        ECtor _ args ->
            List.all check args

        ERecord fields ->
            List.all (\( _, v ) -> check v) fields

        EAccess r _ ->
            check r

        EUpdate r fields ->
            check r && List.all (\( _, v ) -> check v) fields

        ELam x body ->
            if x == target then
                True

            else
                x /= paramName && allCallsDescendOn prog target paramIdx paramName (Set.remove x smaller) body

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollApp expr
            in
            case head of
                EGlobal name ->
                    if name == target then
                        let
                            argOk =
                                case listAt paramIdx args of
                                    Just (EVar argName) ->
                                        Set.member argName smaller

                                    _ ->
                                        False
                        in
                        argOk && List.all check args

                    else if List.member name [ "List.all", "List.any", "List.map", "List.filter", "List.concatMap", "List.filterMap" ] then
                        case args of
                            [ fnArg, collArg ] ->
                                checkHOIterator fnArg collArg []

                            _ ->
                                List.all check args

                    else if List.member name [ "List.foldl", "List.foldr" ] then
                        case args of
                            [ fnArg, initArg, collArg ] ->
                                checkHOIterator fnArg collArg [ initArg ]

                            _ ->
                                List.all check args

                    else if name == "List.map2" then
                        case args of
                            [ fnArg, c1, c2 ] ->
                                checkHOIterator fnArg c1 [ c2 ]

                            _ ->
                                List.all check args

                    else
                        List.all check args

                _ ->
                    check head && List.all check args

        ELet x _ rhs body ->
            check rhs
                && (if x == target then
                        True

                    else
                        x /= paramName && allCallsDescendOn prog target paramIdx paramName (Set.remove x smaller) body
                   )

        EIf c t f ->
            check c && check t && check f

        ECase scrut arms ->
            check scrut
                && List.all
                    (\( pat, body ) ->
                        let
                            bound =
                                patternVars pat

                            gained =
                                extractSmallerFromCase prog paramName smaller scrut pat

                            newSmaller =
                                Set.union (Set.diff smaller bound) gained
                        in
                        if Set.member target bound then
                            True

                        else
                            not (Set.member paramName bound) && allCallsDescendOn prog target paramIdx paramName newSmaller body
                    )
                    arms

        EPrim _ args ->
            List.all check args

        _ ->
            True


extractSmallerFromCase : Program -> String -> Set String -> Expr -> Pattern -> Set String
extractSmallerFromCase prog paramName smaller scrut pat =
    case ( scrut, pat ) of
        ( EVar v, _ ) ->
            if Set.member v smaller then
                patternVars pat

            else if v == paramName then
                strictSubtermVars prog pat

            else
                Set.empty

        ( ECtor c1 sArgs, PCtor c2 pArgs ) ->
            if c1 == c2 && List.length sArgs == List.length pArgs then
                List.map2 (\s p -> extractSmallerFromCase prog paramName smaller s p) sArgs pArgs
                    |> List.foldl Set.union Set.empty

            else
                Set.empty

        ( _, PAs inner _ ) ->
            extractSmallerFromCase prog paramName smaller scrut inner

        _ ->
            Set.empty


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

        PAs inner _ ->
            strictSubtermVars prog inner

        _ ->
            Set.empty


listAt : Int -> List a -> Maybe a
listAt n xs =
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
                    listAt (n - 1) rest


{-| Human-readable pretty printer for Core Elm expressions.
-}
exprToString : Expr -> String
exprToString expr =
    case expr of
        EVar x ->
            x

        EGlobal name ->
            name

        EInt n ->
            String.fromInt n

        EBool True ->
            "True"

        EBool False ->
            "False"

        EString s ->
            "\"" ++ s ++ "\""

        EChar c ->
            "'" ++ String.fromChar c ++ "'"

        EUnit ->
            "()"

        ECtor "[]" [] ->
            "[]"

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            "(" ++ String.join " :: " (List.map exprToString items ++ [ exprToString tail ]) ++ ")"

        ECtor "Pair" [ a, b ] ->
            "( " ++ exprToString a ++ ", " ++ exprToString b ++ " )"

        ECtor c [] ->
            c

        ECtor c args ->
            "(" ++ c ++ " " ++ String.join " " (List.map exprToString args) ++ ")"

        ERecord fields ->
            "{ " ++ String.join ", " (List.map (\( k, v ) -> k ++ " = " ++ exprToString v) fields) ++ " }"

        EAccess r f ->
            exprToString r ++ "." ++ f

        EUpdate r fields ->
            "{ " ++ exprToString r ++ " | " ++ String.join ", " (List.map (\( k, v ) -> k ++ " = " ++ exprToString v) fields) ++ " }"

        ELam x b ->
            "(\\" ++ x ++ " -> " ++ exprToString b ++ ")"

        EApp f a ->
            "(" ++ exprToString f ++ " " ++ exprToString a ++ ")"

        ELet x _ rhs body ->
            "(let " ++ x ++ " = " ++ exprToString rhs ++ " in " ++ exprToString body ++ ")"

        EIf c t f ->
            "(if " ++ exprToString c ++ " then " ++ exprToString t ++ " else " ++ exprToString f ++ ")"

        ECase s _ ->
            "(case " ++ exprToString s ++ " of ...)"

        EPrim op args ->
            primToString op args


primToString : PrimOp -> List Expr -> String
primToString op args =
    case ( op, args ) of
        ( PAdd, [ a, b ] ) ->
            "(" ++ exprToString a ++ " + " ++ exprToString b ++ ")"

        ( PSub, [ a, b ] ) ->
            "(" ++ exprToString a ++ " - " ++ exprToString b ++ ")"

        ( PMul, [ a, b ] ) ->
            "(" ++ exprToString a ++ " * " ++ exprToString b ++ ")"

        ( PIntDiv, [ a, b ] ) ->
            "(" ++ exprToString a ++ " // " ++ exprToString b ++ ")"

        ( PModBy, [ a, b ] ) ->
            "(modBy " ++ exprToString a ++ " " ++ exprToString b ++ ")"

        ( PNeg, [ a ] ) ->
            "(-" ++ exprToString a ++ ")"

        ( PEq, [ a, b ] ) ->
            "(" ++ exprToString a ++ " == " ++ exprToString b ++ ")"

        ( PNeq, [ a, b ] ) ->
            "(" ++ exprToString a ++ " /= " ++ exprToString b ++ ")"

        ( PLt, [ a, b ] ) ->
            "(" ++ exprToString a ++ " < " ++ exprToString b ++ ")"

        ( PLe, [ a, b ] ) ->
            "(" ++ exprToString a ++ " <= " ++ exprToString b ++ ")"

        ( PGt, [ a, b ] ) ->
            "(" ++ exprToString a ++ " > " ++ exprToString b ++ ")"

        ( PGe, [ a, b ] ) ->
            "(" ++ exprToString a ++ " >= " ++ exprToString b ++ ")"

        ( PAnd, [ a, b ] ) ->
            "(" ++ exprToString a ++ " && " ++ exprToString b ++ ")"

        ( POr, [ a, b ] ) ->
            "(" ++ exprToString a ++ " || " ++ exprToString b ++ ")"

        ( PNot, [ a ] ) ->
            "(not " ++ exprToString a ++ ")"

        ( PAppend, [ a, b ] ) ->
            "(" ++ exprToString a ++ " ++ " ++ exprToString b ++ ")"

        ( PStrLen, [ a ] ) ->
            "(String.length " ++ exprToString a ++ ")"

        _ ->
            "<prim>"


{-| Prefix lengths make keys injective even for identifiers and strings
containing delimiters. A separate alpha mode encodes bound occurrences by
lexical depth. Free names and program constants use disjoint tags.
-}
packKey : String -> List String -> String
packKey tag parts =
    tag ++ String.concat (List.map (\s -> String.fromInt (String.length s) ++ ":" ++ s) parts)


sortKey : Sort -> String
sortKey sort =
    let
        pack s =
            String.fromInt (String.length s) ++ ":" ++ s
    in
    case sort of
        Generic name ->
            "g" ++ pack name

        Restricted req name ->
            "r" ++ pack (requirementName req) ++ pack name

        Rigid req name ->
            "s" ++ pack (Maybe.map requirementName req |> Maybe.withDefault "") ++ pack name

        Named name args ->
            "n" ++ pack name ++ String.concat (List.map (sortKey >> pack) args)

        Fields row fields ->
            (Maybe.map (\x -> "o" ++ pack x) row |> Maybe.withDefault "c")
                ++ String.concat (List.map (\( k, t ) -> pack k ++ pack (sortKey t)) fields)


structuralKey : Expr -> String
structuralKey =
    exprKey False Dict.empty 0


equivalent : Expr -> Expr -> Bool
equivalent left right =
    left == right || exprKey True Dict.empty 0 left == exprKey True Dict.empty 0 right


exprKey : Bool -> Dict String Int -> Int -> Expr -> String
exprKey alpha scope depth expr =
    let
        go =
            exprKey alpha scope depth

        binder x =
            if alpha then
                ""

            else
                x

        under names body =
            let
                inner =
                    List.indexedMap (\i n -> ( n, depth + i )) names |> Dict.fromList
            in
            exprKey alpha (Dict.union inner scope) (depth + List.length names) body

        fields =
            List.map (\( k, v ) -> packKey "k" [ k, go v ])

        arm ( pattern, body ) =
            let
                ( shape, names ) =
                    patternKey alpha pattern
            in
            packKey "m" [ shape, under names body ]
    in
    case expr of
        EVar x ->
            case ( alpha, Dict.get x scope ) of
                ( True, Just i ) ->
                    packKey "d" [ String.fromInt i ]

                _ ->
                    packKey "v" [ x ]

        EGlobal name ->
            packKey "g" [ name ]

        EInt n ->
            packKey "i" [ String.fromInt n ]

        EBool True ->
            "t"

        EBool False ->
            "f"

        EString s ->
            packKey "s" [ s ]

        EChar c ->
            packKey "c" [ String.fromChar c ]

        EUnit ->
            "u"

        ECtor "::" [ _, _ ] ->
            let
                ( items, tail ) =
                    listSpine expr
            in
            packKey "l" (go tail :: List.map go items)

        ECtor c args ->
            packKey "C" (c :: List.map go args)

        ERecord fs ->
            packKey "R" (fields fs)

        EAccess r f ->
            packKey "a" [ go r, f ]

        EUpdate r fs ->
            packKey "U" (go r :: fields fs)

        ELam x b ->
            packKey "L" [ binder x, under [ x ] b ]

        EApp f a ->
            packKey "A" [ go f, go a ]

        ELet x signature rhs b ->
            packKey "B" [ binder x, Maybe.map sortKey signature |> Maybe.withDefault "", go rhs, under [ x ] b ]

        EIf c t f ->
            packKey "I" [ go c, go t, go f ]

        ECase scrut arms ->
            packKey "M" (go scrut :: List.map arm arms)

        EPrim op args ->
            packKey "P" (primName op :: List.map go args)


patternKey : Bool -> Pattern -> ( String, List String )
patternKey alpha pat =
    let
        binder name =
            if alpha then
                ""

            else
                name
    in
    case pat of
        PWild ->
            ( "_", [] )

        PVar v ->
            ( packKey "v" [ binder v ], [ v ] )

        PInt i ->
            ( packKey "i" [ String.fromInt i ], [] )

        PUnit ->
            ( "u", [] )

        PBool True ->
            ( "t", [] )

        PBool False ->
            ( "f", [] )

        PChar c ->
            ( packKey "c" [ String.fromChar c ], [] )

        PString s ->
            ( packKey "s" [ s ], [] )

        PAs p x ->
            let
                ( shape, names ) =
                    patternKey alpha p
            in
            ( packKey "a" [ shape, binder x ], x :: names )

        PRecord fields ->
            ( packKey "r" (List.map (\( f, v ) -> packKey "k" [ f, binder v ]) fields), List.map Tuple.second fields )

        PCtor c ps ->
            let
                parts =
                    List.map (patternKey alpha) ps
            in
            ( packKey "C" (c :: List.map Tuple.first parts), List.concatMap Tuple.second parts )


primName : PrimOp -> String
primName op =
    case op of
        PAdd ->
            "PAdd"

        PSub ->
            "PSub"

        PMul ->
            "PMul"

        PIntDiv ->
            "PIntDiv"

        PModBy ->
            "PModBy"

        PNeg ->
            "PNeg"

        PEq ->
            "PEq"

        PNeq ->
            "PNeq"

        PLt ->
            "PLt"

        PLe ->
            "PLe"

        PGt ->
            "PGt"

        PGe ->
            "PGe"

        PAnd ->
            "PAnd"

        POr ->
            "POr"

        PNot ->
            "PNot"

        PAppend ->
            "PAppend"

        PStrLen ->
            "PStrLen"
