module Prover.Elm exposing
    ( CtorDecl
    , Expr(..)
    , FuncDecl
    , Pattern(..)
    , PrimOp(..)
    , Program
    , TypeDecl
    , addFunc
    , addType
    , admitStructural
    , emptyProgram
    , exprToString
    , freeVars
    , hasMutualCycle
    , headsDistinct
    , isSafeInt
    , isStructurallyTerminating
    , isTotalExpr
    , isValue
    , matchPattern
    , preludeProgram
    , safeMax
    , safeMin
    , stepRaw
    , stepTotal
    , subst
    , substMany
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
    , recFields : List Int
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


type alias Program =
    { types : Dict String TypeDecl
    , funcs : Dict String FuncDecl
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


type Expr
    = EVar String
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
    | ELet String Expr Expr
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


emptyProgram : Program
emptyProgram =
    { types = Dict.empty
    , funcs = Dict.empty
    }


addType : TypeDecl -> Program -> Program
addType decl prog =
    { prog | types = Dict.insert decl.name decl prog.types }


addFunc : FuncDecl -> Program -> Program
addFunc decl prog =
    { prog | funcs = Dict.insert decl.name decl prog.funcs }


{-| Standard Elm prelude types and pure algebraic models of core functions.
-}
preludeProgram : Program
preludeProgram =
    emptyProgram
        |> addType
            { name = "Bool"
            , ctors =
                [ { name = "True", arity = 0, recFields = [] }
                , { name = "False", arity = 0, recFields = [] }
                ]
            }
        |> addType
            { name = "Unit"
            , ctors = [ { name = "()", arity = 0, recFields = [] } ]
            }
        |> addType
            { name = "Nat"
            , ctors =
                [ { name = "Zero", arity = 0, recFields = [] }
                , { name = "Succ", arity = 1, recFields = [ 0 ] }
                ]
            }
        |> addType
            { name = "List"
            , ctors =
                [ { name = "[]", arity = 0, recFields = [] }
                , { name = "::", arity = 2, recFields = [ 1 ] }
                ]
            }
        |> addType
            { name = "Maybe"
            , ctors =
                [ { name = "Nothing", arity = 0, recFields = [] }
                , { name = "Just", arity = 1, recFields = [] }
                ]
            }
        |> addType
            { name = "Result"
            , ctors =
                [ { name = "Err", arity = 1, recFields = [] }
                , { name = "Ok", arity = 1, recFields = [] }
                ]
            }
        |> addType
            { name = "Order"
            , ctors =
                [ { name = "LT", arity = 0, recFields = [] }
                , { name = "EQ", arity = 0, recFields = [] }
                , { name = "GT", arity = 0, recFields = [] }
                ]
            }
        |> addType
            { name = "Pair"
            , ctors = [ { name = "Pair", arity = 2, recFields = [] } ]
            }
        |> addType
            { name = "Triple"
            , ctors = [ { name = "Triple", arity = 3, recFields = [] } ]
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
                      , ECtor "::" [ EVar "h", EApp (EApp (EVar "List.append") (EVar "t")) (EVar "ys") ]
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
                      , EPrim PAdd [ EInt 1, EApp (EVar "List.length") (EVar "t") ]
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
                            , EApp (EApp (EVar "List.map") (EVar "f")) (EVar "t")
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
                                (EApp (EVar "List.foldl") (EVar "f"))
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
                            (ECtor "::" [ EVar "h", EApp (EApp (EVar "List.filter") (EVar "p")) (EVar "t") ])
                            (EApp (EApp (EVar "List.filter") (EVar "p")) (EVar "t"))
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
                            (EApp (EApp (EVar "List.member") (EVar "x")) (EVar "t"))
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
                        (EApp (EVar "List.foldl")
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
                      , EApp (EApp (EVar "f") (EVar "h")) (EApp (EApp (EApp (EVar "List.foldr") (EVar "f")) (EVar "acc")) (EVar "t"))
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
                      , EPrim PAnd [ EApp (EVar "p") (EVar "h"), EApp (EApp (EVar "List.all") (EVar "p")) (EVar "t") ]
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
                      , EPrim POr [ EApp (EVar "p") (EVar "h"), EApp (EApp (EVar "List.any") (EVar "p")) (EVar "t") ]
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
                              , ECtor "::" [ EVar "v", EApp (EApp (EVar "List.filterMap") (EVar "f")) (EVar "t") ]
                              )
                            , ( PCtor "Nothing" []
                              , EApp (EApp (EVar "List.filterMap") (EVar "f")) (EVar "t")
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
                      , EApp (EApp (EVar "List.append") (EApp (EVar "f") (EVar "h")))
                            (EApp (EApp (EVar "List.concatMap") (EVar "f")) (EVar "t"))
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
                          , ECtor "::" [ EVar "h", EApp (EApp (EVar "List.take") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "t") ]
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
                          , EApp (EApp (EVar "List.drop") (EPrim PSub [ EVar "n", EInt 1 ])) (EVar "t")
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
                                    , EApp (EApp (EApp (EVar "List.map2") (EVar "f")) (EVar "xt")) (EVar "yt")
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
            , body = EApp (EApp (EApp (EVar "List.indexedMapFrom") (EInt 0)) (EVar "f")) (EVar "xs")
            , isTotal = True
            }
        |> addFunc
            { name = "List.indexedMapFrom"
            , params = [ "i", "f", "xs" ]
            , body =
                ECase (EVar "xs")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PVar "h", PVar "t" ]
                      , ECtor "::"
                            [ EApp (EApp (EVar "f") (EVar "i")) (EVar "h")
                            , EApp (EApp (EApp (EVar "List.indexedMapFrom") (EPrim PAdd [ EVar "i", EInt 1 ])) (EVar "f")) (EVar "t")
                            ]
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Set.singleton"
            , params = [ "k" ]
            , body = ECtor "::" [ EVar "k", ECtor "[]" [] ]
            , isTotal = True
            }
        |> addFunc
            { name = "Set.isEmpty"
            , params = [ "s" ]
            , body = EApp (EVar "List.isEmpty") (EVar "s")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.size"
            , params = [ "s" ]
            , body = EApp (EVar "List.length") (EVar "s")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.fromList"
            , params = [ "xs" ]
            , body =
                EApp
                    (EApp
                        (EApp (EVar "List.foldl") (ELam "x" (ELam "acc" (EApp (EApp (EVar "Set.insert") (EVar "x")) (EVar "acc")))))
                        (ECtor "[]" [])
                    )
                    (EVar "xs")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.diff"
            , params = [ "a", "b" ]
            , body =
                EApp
                    (EApp (EVar "List.filter")
                        (ELam "x" (EPrim PNot [ EApp (EApp (EVar "Set.member") (EVar "x")) (EVar "b") ]))
                    )
                    (EVar "a")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.intersect"
            , params = [ "a", "b" ]
            , body =
                EApp
                    (EApp (EVar "List.filter")
                        (ELam "x" (EApp (EApp (EVar "Set.member") (EVar "x")) (EVar "b")))
                    )
                    (EVar "a")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.foldl"
            , params = [ "f", "acc", "s" ]
            , body = EApp (EApp (EApp (EVar "List.foldl") (EVar "f")) (EVar "acc")) (EVar "s")
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.values"
            , params = [ "d" ]
            , body =
                EApp
                    (EApp (EVar "List.map") (ELam "p" (EApp (EVar "Tuple.second") (EVar "p"))))
                    (EVar "d")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.empty"
            , params = []
            , body = ECtor "[]" []
            , isTotal = True
            }
        |> addFunc
            { name = "Set.member"
            , params = [ "k", "s" ]
            , body = EApp (EApp (EVar "List.member") (EVar "k")) (EVar "s")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.insert"
            , params = [ "k", "s" ]
            , body =
                EIf (EApp (EApp (EVar "List.member") (EVar "k")) (EVar "s"))
                    (EVar "s")
                    (ECtor "::" [ EVar "k", EVar "s" ])
            , isTotal = True
            }
        |> addFunc
            { name = "Set.remove"
            , params = [ "k", "s" ]
            , body =
                EApp
                    (EApp (EVar "List.filter")
                        (ELam "x" (EPrim PNeq [ EVar "x", EVar "k" ]))
                    )
                    (EVar "s")
            , isTotal = True
            }
        |> addFunc
            { name = "Set.union"
            , params = [ "a", "b" ]
            , body =
                EApp
                    (EApp (EApp (EVar "List.foldl") (ELam "x" (ELam "acc" (EApp (EApp (EVar "Set.insert") (EVar "x")) (EVar "acc"))))) (EVar "b"))
                    (EVar "a")
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.empty"
            , params = []
            , body = ECtor "[]" []
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.singleton"
            , params = [ "k", "v" ]
            , body = ECtor "::" [ ECtor "Pair" [ EVar "k", EVar "v" ], ECtor "[]" [] ]
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.isEmpty"
            , params = [ "d" ]
            , body = EApp (EVar "List.isEmpty") (EVar "d")
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.toList"
            , params = [ "d" ]
            , body = EVar "d"
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.get"
            , params = [ "k", "d" ]
            , body =
                ECase (EVar "d")
                    [ ( PCtor "[]" [], ECtor "Nothing" [] )
                    , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ]
                      , EIf (EPrim PEq [ EVar "k", EVar "ek" ])
                            (ECtor "Just" [ EVar "ev" ])
                            (EApp (EApp (EVar "Dict.get") (EVar "k")) (EVar "rest"))
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.insert"
            , params = [ "k", "v", "d" ]
            , body =
                ECtor "::"
                    [ ECtor "Pair" [ EVar "k", EVar "v" ]
                    , EApp (EApp (EVar "Dict.remove") (EVar "k")) (EVar "d")
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.remove"
            , params = [ "k", "d" ]
            , body =
                ECase (EVar "d")
                    [ ( PCtor "[]" [], ECtor "[]" [] )
                    , ( PCtor "::" [ PCtor "Pair" [ PVar "ek", PVar "ev" ], PVar "rest" ]
                      , EIf (EPrim PEq [ EVar "k", EVar "ek" ])
                            (EApp (EApp (EVar "Dict.remove") (EVar "k")) (EVar "rest"))
                            (ECtor "::"
                                [ ECtor "Pair" [ EVar "ek", EVar "ev" ]
                                , EApp (EApp (EVar "Dict.remove") (EVar "k")) (EVar "rest")
                                ]
                            )
                      )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Dict.member"
            , params = [ "k", "d" ]
            , body =
                ECase (EApp (EApp (EVar "Dict.get") (EVar "k")) (EVar "d"))
                    [ ( PCtor "Just" [ PWild ], EBool True )
                    , ( PCtor "Nothing" [], EBool False )
                    ]
            , isTotal = True
            }
        |> addFunc
            { name = "Array.empty"
            , params = []
            , body = ECtor "[]" []
            , isTotal = True
            }
        |> addFunc
            { name = "Array.length"
            , params = [ "arr" ]
            , body = EApp (EVar "List.length") (EVar "arr")
            , isTotal = True
            }
        |> addFunc
            { name = "Array.push"
            , params = [ "x", "arr" ]
            , body = EApp (EApp (EVar "List.append") (EVar "arr")) (ECtor "::" [ EVar "x", ECtor "[]" [] ])
            , isTotal = True
            }
        |> addFunc
            { name = "Array.map"
            , params = [ "f", "arr" ]
            , body = EApp (EApp (EVar "List.map") (EVar "f")) (EVar "arr")
            , isTotal = True
            }
        |> addFunc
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
                                (EApp (EApp (EVar "Array.get") (EPrim PSub [ EVar "i", EInt 1 ])) (EVar "t"))
                          )
                        ]
                    )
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
            case Dict.get name prog.funcs of
                Just f ->
                    not (List.isEmpty f.params)

                Nothing ->
                    True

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

        ECtor _ args ->
            List.all (\a -> isValue prog a) args

        ERecord fields ->
            List.all (\( _, v ) -> isValue prog v) fields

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
        EVar fname ->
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
    case expr of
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

        EVar name ->
            case Dict.get name prog.funcs of
                Just f ->
                    f.isTotal

                Nothing ->
                    True

        ELam _ body ->
            isTotalExpr prog body

        ECtor _ args ->
            List.all (\a -> isTotalExpr prog a) args

        ERecord fields ->
            List.all (\( _, v ) -> isTotalExpr prog v) fields

        EAccess rec _ ->
            isTotalExpr prog rec

        EUpdate rec fields ->
            isTotalExpr prog rec && List.all (\( _, v ) -> isTotalExpr prog v) fields

        ELet _ rhs body ->
            isTotalExpr prog rhs && isTotalExpr prog body

        EIf c t f ->
            isTotalExpr prog c && isTotalExpr prog t && isTotalExpr prog f

        ECase scrut arms ->
            isTotalExpr prog scrut && List.all (\( _, b ) -> isTotalExpr prog b) arms

        EPrim _ args ->
            List.all (\a -> isTotalExpr prog a) args

        EApp fn arg ->
            isTotalExpr prog fn
                && isTotalExpr prog arg
                && (let
                        ( head, args ) =
                            unrollApp expr
                    in
                    case head of
                        EVar fname ->
                            case Dict.get fname prog.funcs of
                                Just f ->
                                    f.isTotal
                                        && List.length args
                                        <= List.length f.params
                                        && (if
                                                List.member fname
                                                    [ "List.map"
                                                    , "Array.map"
                                                    , "List.filter"
                                                    , "List.all"
                                                    , "List.any"
                                                    , "List.foldl"
                                                    , "List.foldr"
                                                    , "List.filterMap"
                                                    , "List.concatMap"
                                                    , "List.map2"
                                                    , "List.indexedMap"
                                                    , "Maybe.map"
                                                    , "Maybe.andThen"
                                                    , "Maybe.map2"
                                                    , "Maybe.map3"
                                                    , "Set.foldl"
                                                    ]
                                            then
                                                case args of
                                                    (ELam _ _) :: _ ->
                                                        True

                                                    (EVar fnArg) :: _ ->
                                                        case Dict.get fnArg prog.funcs of
                                                            Just ff ->
                                                                ff.isTotal

                                                            Nothing ->
                                                                False

                                                    (EApp _ _) :: _ ->
                                                        True

                                                    [] ->
                                                        True

                                                    _ ->
                                                        False

                                            else
                                                True
                                           )

                                Nothing ->
                                    False

                        _ ->
                            False
                   )


{-| Collect free variables in an expression.
-}
freeVars : Expr -> Set String
freeVars expr =
    case expr of
        EVar x ->
            Set.singleton x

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

        ELet x rhs body ->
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
        Set.foldl
            (\s acc ->
                if String.length s >= String.length acc then
                    s ++ "_"

                else
                    acc
            )
            (base ++ "_")
            avoid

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

        ELet x rhs body ->
            let
                rhs2 =
                    substEnv env rhs

                envWithout =
                    Dict.remove x env
            in
            if Dict.isEmpty envWithout then
                ELet x rhs2 body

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
                    ELet fresh rhs2 (substEnv (Dict.insert x (EVar fresh) envWithout) body)

                else
                    ELet x rhs2 (substEnv envWithout body)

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


stepCore : Bool -> Program -> Expr -> Maybe Expr
stepCore allowNonTotal prog expr =
    let
        canPass e =
            isValue prog e || (not allowNonTotal && isTotalExpr prog e)
    in
    case expr of
        EVar name ->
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

        ECtor c args ->
            Tuple.first
                (List.foldl
                    (\x ( done, prefixRev ) ->
                        case done of
                            Just acc ->
                                ( Just (acc ++ [ x ]), prefixRev )

                            Nothing ->
                                case prefixRev of
                                    Just prev ->
                                        case stepCore allowNonTotal prog x of
                                            Just x2 ->
                                                ( Just (List.reverse prev ++ [ x2 ]), Nothing )

                                            Nothing ->
                                                if canPass x then
                                                    ( Nothing, Just (x :: prev) )

                                                else
                                                    ( Nothing, Nothing )

                                    Nothing ->
                                        ( Nothing, Nothing )
                    )
                    ( Nothing, Just [] )
                    args
                )
                |> Maybe.map (ECtor c)

        ERecord fields ->
            Tuple.first
                (List.foldl
                    (\kv accPair ->
                        case kv of
                            ( k, v ) ->
                                case accPair of
                                    ( done, prefixRev ) ->
                                        case done of
                                            Just acc ->
                                                ( Just (acc ++ [ ( k, v ) ]), prefixRev )

                                            Nothing ->
                                                case prefixRev of
                                                    Just prev ->
                                                        case stepCore allowNonTotal prog v of
                                                            Just v2 ->
                                                                ( Just (List.reverse prev ++ [ ( k, v2 ) ]), Nothing )

                                                            Nothing ->
                                                                if canPass v then
                                                                    ( Nothing, Just (( k, v ) :: prev) )

                                                                else
                                                                    ( Nothing, Nothing )

                                                    Nothing ->
                                                        ( Nothing, Nothing )
                    )
                    ( Nothing, Just [] )
                    fields
                )
                |> Maybe.map ERecord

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
                        case
                            Tuple.first
                                (List.foldl
                                    (\kv accPair ->
                                        case kv of
                                            ( k, v ) ->
                                                case accPair of
                                                    ( done, prefixRev ) ->
                                                        case done of
                                                            Just acc ->
                                                                ( Just (acc ++ [ ( k, v ) ]), prefixRev )

                                                            Nothing ->
                                                                case prefixRev of
                                                                    Just prev ->
                                                                        case stepCore allowNonTotal prog v of
                                                                            Just v2 ->
                                                                                ( Just (List.reverse prev ++ [ ( k, v2 ) ]), Nothing )

                                                                            Nothing ->
                                                                                if canPass v then
                                                                                    ( Nothing, Just (( k, v ) :: prev) )

                                                                                else
                                                                                    ( Nothing, Nothing )

                                                                    Nothing ->
                                                                        ( Nothing, Nothing )
                                    )
                                    ( Nothing, Just [] )
                                    fields
                                )
                        of
                            Just fields2 ->
                                Just (EUpdate rec fields2)

                            Nothing ->
                                case rec of
                                    ERecord orig ->
                                        Just (ERecord (applyRecordUpdates orig fields))

                                    _ ->
                                        Nothing

        ELet x rhs body ->
            case stepCore allowNonTotal prog rhs of
                Just r ->
                    Just (ELet x r body)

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
                    case
                        Tuple.first
                            (List.foldl
                                (\x ( done, prefixRev ) ->
                                    case done of
                                        Just acc ->
                                            ( Just (acc ++ [ x ]), prefixRev )

                                        Nothing ->
                                            case prefixRev of
                                                Just prev ->
                                                    case stepCore allowNonTotal prog x of
                                                        Just x2 ->
                                                            ( Just (List.reverse prev ++ [ x2 ]), Nothing )

                                                        Nothing ->
                                                            if canPass x then
                                                                ( Nothing, Just (x :: prev) )

                                                            else
                                                                ( Nothing, Nothing )

                                                Nothing ->
                                                    ( Nothing, Nothing )
                                )
                                ( Nothing, Just [] )
                                args
                            )
                    of
                        Just args2 ->
                            Just (EPrim op args2)

                        Nothing ->
                            evalPrim op args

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
                                                EVar fname ->
                                                    case Dict.get fname prog.funcs of
                                                        Just f ->
                                                            let
                                                                arity =
                                                                    List.length f.params
                                                            in
                                                            if arity > 0 && List.length allArgs == arity && (allowNonTotal || f.isTotal) && List.all canPass allArgs then
                                                                let
                                                                    unfolded =
                                                                        applyBindings (List.map2 Tuple.pair f.params allArgs) f.body

                                                                    isSelfRec =
                                                                        Set.member fname (freeVars f.body)

                                                                    immediatelyStuckCase =
                                                                        case unfolded of
                                                                            ECase scrut arms ->
                                                                                matchArms scrut arms == Nothing && canPass scrut

                                                                            ELet _ _ (ECase scrut arms) ->
                                                                                matchArms scrut arms == Nothing && canPass scrut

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


rebuildApp : Expr -> List Expr -> Expr
rebuildApp head args =
    List.foldl (\a f -> EApp f a) head args


substMany : List ( String, Expr ) -> Expr -> Expr
substMany =
    applyBindings


applyBindings : List ( String, Expr ) -> Expr -> Expr
applyBindings bindings body =
    -- Simultaneous capture-avoiding substitution via fresh intermediates
    let
        avoid =
            List.foldl (\( _, v ) acc -> Set.union (freeVars v) acc) (freeVars body) bindings
                |> Set.union (Set.fromList (List.map Tuple.first bindings))

        ( temps, renamedBody, _ ) =
            List.foldl
                (\( k, v ) ( tAcc, bAcc, av ) ->
                    let
                        tmp =
                            freshName av ("$arg_" ++ k)
                    in
                    ( ( tmp, v ) :: tAcc
                    , subst k (EVar tmp) bAcc
                    , Set.insert tmp av
                    )
                )
                ( [], body, avoid )
                bindings
    in
    List.foldl (\( tmp, v ) acc -> subst tmp v acc) renamedBody temps


stepFirstList : (Expr -> Maybe Expr) -> Program -> List Expr -> Maybe (List Expr)
stepFirstList step prog items =
    case items of
        [] ->
            Nothing

        x :: xs ->
            if isValue prog x then
                stepFirstList step prog xs |> Maybe.map (\xs2 -> x :: xs2)

            else
                step x |> Maybe.map (\x2 -> x2 :: xs)


stepFirstField : (Expr -> Maybe Expr) -> Program -> List ( String, Expr ) -> Maybe (List ( String, Expr ))
stepFirstField step prog fields =
    case fields of
        [] ->
            Nothing

        ( k, v ) :: rest ->
            if isValue prog v then
                stepFirstField step prog rest |> Maybe.map (\r2 -> ( k, v ) :: r2)

            else
                step v |> Maybe.map (\v2 -> ( k, v2 ) :: rest)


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


stepPrim : (Expr -> Maybe Expr) -> Program -> PrimOp -> List Expr -> Maybe Expr
stepPrim step prog op args =
    -- Short-circuiting operators evaluate left operand first and check before RHS!
    case ( op, args ) of
        ( PAnd, [ a, b ] ) ->
            case a of
                EBool False ->
                    Just (EBool False)

                EBool True ->
                    Just b

                _ ->
                    step a |> Maybe.map (\a2 -> EPrim PAnd [ a2, b ])

        ( POr, [ a, b ] ) ->
            case a of
                EBool True ->
                    Just (EBool True)

                EBool False ->
                    Just b

                _ ->
                    step a |> Maybe.map (\a2 -> EPrim POr [ a2, b ])

        _ ->
            case stepFirstList step prog args of
                Just args2 ->
                    Just (EPrim op args2)

                Nothing ->
                    evalPrim op args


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
                if b == 0 then
                    Just (EInt 0)

                else if a >= -2147483648 && a <= 2147483647 && b >= -2147483648 && b <= 2147483647 then
                    Just (EInt (a // b))

                else
                    Nothing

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

        ( PLt, [ EInt a, EInt b ] ) ->
            Just (EBool (a < b))

        ( PLe, [ EInt a, EInt b ] ) ->
            Just (EBool (a <= b))

        ( PGt, [ EInt a, EInt b ] ) ->
            Just (EBool (a > b))

        ( PGe, [ EInt a, EInt b ] ) ->
            Just (EBool (a >= b))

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


{-| Structural equality on ground values (returns Nothing if any free variable
or function blocks decidability).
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

        ( ECtor c1 xs, ECtor c2 ys ) ->
            if c1 /= c2 || List.length xs /= List.length ys then
                Just False

            else
                List.map2 (\x y -> evalStructEq x y) xs ys
                    |> List.foldr
                        (\item acc ->
                            case ( item, acc ) of
                                ( Just False, _ ) ->
                                    Just False

                                ( Just True, Just True ) ->
                                    Just True

                                ( _, Just False ) ->
                                    Just False

                                _ ->
                                    Nothing
                        )
                        (Just True)

        ( ERecord fs1, ERecord fs2 ) ->
            if List.length fs1 /= List.length fs2 then
                Just False

            else
                List.map
                    (\( k, v1 ) ->
                        case lookupField k fs2 of
                            Nothing ->
                                Just False

                            Just v2 ->
                                evalStructEq v1 v2
                    )
                    fs1
                    |> List.foldr
                        (\item acc ->
                            case ( item, acc ) of
                                ( Just False, _ ) ->
                                    Just False

                                ( Just True, Just True ) ->
                                    Just True

                                ( _, Just False ) ->
                                    Just False

                                _ ->
                                    Nothing
                        )
                        (Just True)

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
        otherCallees =
            Set.remove func.name (directCallees prog func.body)
    in
    Set.foldl
        (\callee acc -> acc || canReach prog callee func.name Set.empty)
        False
        otherCallees


isStructurallyTerminating : Program -> FuncDecl -> Bool
isStructurallyTerminating prog func =
    if hasMutualCycle prog func then
        False

    else
        let
            calls =
                collectSelfCalls func.name Set.empty func.body
        in
        if List.isEmpty calls then
            True

        else
            let
                indexedParams =
                    List.indexedMap Tuple.pair func.params
            in
            List.any
                (\( idx, pName ) ->
                    allCallsDescendOn prog func.name idx pName Set.empty func.body
                )
                indexedParams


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


canReach : Program -> String -> String -> Set String -> Bool
canReach prog cur target visited =
    if cur == target then
        True

    else if Set.member cur visited then
        False

    else
        case Dict.get cur prog.funcs of
            Nothing ->
                False

            Just f ->
                let
                    nextVisited =
                        Set.insert cur visited

                    nexts =
                        directCallees prog f.body
                in
                Set.foldl
                    (\n acc -> acc || canReach prog n target nextVisited)
                    False
                    nexts


collectSelfCalls : String -> Set String -> Expr -> List (List Expr)
collectSelfCalls target shadowed expr =
    case expr of
        EVar name ->
            if name == target && not (Set.member name shadowed) then
                [ [] ]

            else
                []

        ECtor _ args ->
            List.concatMap (collectSelfCalls target shadowed) args

        ERecord fields ->
            List.concatMap (\( _, v ) -> collectSelfCalls target shadowed v) fields

        EAccess r _ ->
            collectSelfCalls target shadowed r

        EUpdate r fields ->
            collectSelfCalls target shadowed r
                ++ List.concatMap (\( _, v ) -> collectSelfCalls target shadowed v) fields

        ELam x body ->
            collectSelfCalls target (Set.insert x shadowed) body

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollApp expr

                inArgs =
                    List.concatMap (collectSelfCalls target shadowed) args
            in
            case head of
                EVar name ->
                    if name == target && not (Set.member name shadowed) then
                        args :: inArgs

                    else
                        inArgs

                _ ->
                    collectSelfCalls target shadowed head ++ inArgs

        ELet x rhs body ->
            collectSelfCalls target shadowed rhs
                ++ collectSelfCalls target (Set.insert x shadowed) body

        EIf c t f ->
            collectSelfCalls target shadowed c
                ++ collectSelfCalls target shadowed t
                ++ collectSelfCalls target shadowed f

        ECase scrut arms ->
            collectSelfCalls target shadowed scrut
                ++ List.concatMap
                    (\( pat, body ) ->
                        collectSelfCalls target (Set.union shadowed (patternVars pat)) body
                    )
                    arms

        EPrim _ args ->
            List.concatMap (collectSelfCalls target shadowed) args

        _ ->
            []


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
                                allCallsDescendOn prog target paramIdx paramName (Set.insert elemVar smaller) body

                            _ ->
                                -- Partially applied self-call like `List.all (isValue prog) args`
                                let
                                    ( fHead, fArgs ) =
                                        unrollApp fnArg
                                in
                                case fHead of
                                    EVar name ->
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
        EVar name ->
            -- Bare unapplied self-reference cannot be checked for descent
            name /= target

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
                allCallsDescendOn prog target paramIdx paramName (Set.remove x smaller) body

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollApp expr
            in
            case head of
                EVar name ->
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

        ELet x rhs body ->
            check rhs
                && (if x == target then
                        True

                    else
                        allCallsDescendOn prog target paramIdx paramName (Set.remove x smaller) body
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
                            allCallsDescendOn prog target paramIdx paramName newSmaller body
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
        PCtor ctorName subPats ->
            case findCtor prog ctorName of
                Just ctorDecl ->
                    List.indexedMap Tuple.pair subPats
                        |> List.foldl
                            (\( i, p ) acc ->
                                if List.member i ctorDecl.recFields then
                                    Set.union acc (patternVars p)

                                else
                                    acc
                            )
                            Set.empty

                Nothing ->
                    -- Unknown constructor: conservatively allow no descent
                    Set.empty

        PAs inner _ ->
            strictSubtermVars prog inner

        _ ->
            Set.empty


findCtor : Program -> String -> Maybe CtorDecl
findCtor prog ctorName =
    Dict.values prog.types
        |> List.concatMap .ctors
        |> List.filter (\c -> c.name == ctorName)
        |> List.head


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

        ECtor "::" [ h, t ] ->
            "(" ++ exprToString h ++ " :: " ++ exprToString t ++ ")"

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

        ELet x rhs body ->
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
