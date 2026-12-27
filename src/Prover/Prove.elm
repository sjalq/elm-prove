module Prover.Prove exposing
    ( ProofResult
    , SourceFile
    , VerifyReport
    , parseAndLower
    , verifyProject
    , verifySelfCheck
    )

{-| Untrusted proof discovery engine for `elm-prove`.

Parses ordinary `.elm` app modules and `Proof`-importing proof modules via
`stil4m/elm-syntax`, lowers declarations into `Prover.Elm.Program`, elaborates
`Proof` combinators (`claim`, `when`, `assume`, `refl`, `compute`, `rewrite`,
`rewriteRev`, `use`, `split`, `left`, `right`, `impossible`, `discriminate`,
`inject`, `byCases`, `induct`, `natInduct`, `auto`, `omega`, `simp`, `todo`,
`requires`, `terminatesBy`), and emits self-contained `Check.Certificate` DAGs.

NOTHING in this module is trusted: every emitted theorem is validated by
`Check.accept` (and, when `requireSpec` is True, expanded via `Check.expandToSpec`
and replayed through `Spec.replaySteps` to obtain an opaque `Spec.Theorem`).

-}

import Array exposing (Array)
import Dict exposing (Dict)
import Elm.Parser
import Elm.Syntax.Declaration as Decl exposing (Declaration(..))
import Elm.Syntax.Exposing as Exposing exposing (Exposing(..), TopLevelExpose(..))
import Elm.Syntax.Expression as Syn exposing (Expression(..), Function, LetDeclaration(..))
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Import exposing (Import)
import Elm.Syntax.Module as SynModule
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.Pattern as SynPat
import Elm.Syntax.TypeAnnotation as TypeAnn exposing (TypeAnnotation(..))
import Prover.Check as Check exposing (CertNode(..), Certificate, Fact)
import Prover.Elm as Elm exposing (CtorDecl, Expr(..), FuncDecl, Pattern(..), PrimOp(..), Program, TypeDecl)
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Theorem)
import Set exposing (Set)


type alias SourceFile =
    { path : String
    , content : String
    }


type alias ProofResult =
    { moduleName : String
    , name : String
    , kind : String
    , goal : String
    , passed : Bool
    , specVerified : Bool
    , certificate : Maybe Certificate
    , nodeCount : Int
    , specStepCount : Int
    , message : String
    }


type alias VerifyReport =
    { ok : Bool
    , program : Program
    , results : List ProofResult
    , errors : List String
    }


type alias ParsedModule =
    { path : String
    , name : String
    , file : File
    , isProofModule : Bool
    , isProofLib : Bool
    }


type alias ModuleIndex =
    { exportedFuncs : Dict String (List String)
    , ctorArity : Dict String Int
    , ctorType : Dict String String
    , typeNames : Dict String String
    , recordAliases : Dict String (List String)
    }


type alias LowerEnv =
    { modName : String
    , aliases : Dict String String
    , exposedFuncs : Dict String String
    , exposedTypes : Dict String String
    , index : ModuleIndex
    , locals : Set String
    , lifted : List FuncDecl
    , counter : Int
    }


type alias VerifiedLemma =
    { name : String
    , formula : Formula
    , certificate : Certificate
    }


type alias Builder =
    { prog : Program
    , nodes : List CertNode
    , facts : Array Fact
    , lemmaCache : Dict String Int
    }


type alias ProofCtx =
    { prog : Program
    , lemmas : Dict String VerifiedLemma
    , hyps : List ( Formula, Int )
    , paramTypes : Dict String String
    , selfName : String
    , selfParams : List String
    , ihVar : Maybe String
    , ihFormula : Maybe Formula
    }


type alias RawProofDecl =
    { modName : String
    , env : LowerEnv
    , func : Function
    , paramNames : List String
    , paramTypes : Dict String String
    , isProofReturn : Bool
    }


type ProofError
    = HoleError Formula (List Formula)
    | Failure String


{-| Parse, lower, and verify all proof declarations, `terminatesBy` measures,
and `requires` call-site contracts across a set of `.elm` source files.
-}
verifyProject : { requireSpec : Bool } -> List SourceFile -> VerifyReport
verifyProject opts files =
    case parseAllFiles files of
        Err errs ->
            { ok = False
            , program = Elm.preludeProgram
            , results = []
            , errors = errs
            }

        Ok parsedMods ->
            let
                ( initialProg, proofDecls, appModEnvs ) =
                    lowerAllModules parsedMods

                -- Pass 1: certifies `terminatesBy` declarations through Spec.admitMeasured,
                -- then re-runs fixed-point totality so callers of newly-certified functions
                -- (like `Check.checkNode`/`Check.accept` calling `Check.reduce`) also become total!
                ( progAfterMeasuresRaw, measureResults ) =
                    processMeasures opts initialProg proofDecls

                progAfterMeasures =
                    computeTotalityFixedPoint progAfterMeasuresRaw

                -- Pass 2: certifies theorem proofs in source order
                ( theoremResults, verifiedLemmas ) =
                    processTheorems opts progAfterMeasures proofDecls

                -- Pass 3: certifies `requires` call-site contracts across all app modules
                requiresResults =
                    processRequires opts progAfterMeasures verifiedLemmas appModEnvs proofDecls

                allResults =
                    measureResults ++ theoremResults ++ requiresResults

                allPassed =
                    List.all .passed allResults
            in
            { ok = allPassed
            , program = progAfterMeasures
            , results = allResults
            , errors = []
            }


{-| Self-verification entry point: runs `verifyProject { requireSpec = True }`
over the actual `Prover.Elm`, `Prover.Spec`, `Prover.Check`, `ElmProof`, and
`CheckProof` source files, and requires that `CheckProof.acceptSound` produces
a closed opaque `Spec.Theorem` tying `Prover.Check.accept` to `Prover.Spec.derives`.
-}
verifySelfCheck : List SourceFile -> VerifyReport
verifySelfCheck files =
    let
        report =
            verifyProject { requireSpec = True } files

        hasAcceptSound =
            List.any
                (\r ->
                    r.moduleName
                        == "CheckProof"
                        && r.name
                        == "acceptSound"
                        && r.passed
                        && r.specVerified
                )
                report.results

        hasReduceSound =
            List.any
                (\r ->
                    r.moduleName
                        == "CheckProof"
                        && r.name
                        == "reduceSound"
                        && r.passed
                        && r.specVerified
                )
                report.results

        hasCheckFunc =
            Dict.member "Prover.Check.accept" report.program.funcs
                && Dict.member "Prover.Spec.derives" report.program.funcs

        extraErrors =
            (if hasCheckFunc then
                []

             else
                [ "Self-check missing lowered Prover.Check.accept or Prover.Spec.derives in Program" ]
            )
                ++ (if hasReduceSound then
                        []

                    else
                        [ "Self-check missing Spec-verified CheckProof.reduceSound theorem" ]
                   )
                ++ (if hasAcceptSound then
                        []

                    else
                        [ "Self-check missing Spec-verified CheckProof.acceptSound theorem" ]
                   )
    in
    { report
        | ok = report.ok && List.isEmpty extraErrors
        , errors = report.errors ++ extraErrors
    }


{-| Parse and lower app modules into a `Prover.Elm.Program` (used by `replay` and tests).
-}
parseAndLower : List SourceFile -> Result (List String) Program
parseAndLower files =
    parseAllFiles files
        |> Result.map
            (\parsedMods ->
                let
                    ( prog, _, _ ) =
                        lowerAllModules parsedMods
                in
                prog
            )



-- PARSING & LOWERING


parseAllFiles : List SourceFile -> Result (List String) (List ParsedModule)
parseAllFiles files =
    let
        go remaining acc errs =
            case remaining of
                [] ->
                    if List.isEmpty errs then
                        Ok (List.reverse acc)

                    else
                        Err (List.reverse errs)

                sf :: rest ->
                    case Elm.Parser.parseToFile sf.content of
                        Err deadEnds ->
                            let
                                loc =
                                    case deadEnds of
                                        d :: _ ->
                                            " at line " ++ String.fromInt d.row ++ ", col " ++ String.fromInt d.col

                                        [] ->
                                            ""
                            in
                            go rest acc (("Parse error in " ++ sf.path ++ loc) :: errs)

                        Ok file ->
                            let
                                modName =
                                    SynModule.moduleName (Node.value file.moduleDefinition)
                                        |> String.join "."

                                importsProof =
                                    List.any
                                        (\(Node _ imp) -> Node.value imp.moduleName == [ "Proof" ])
                                        file.imports
                            in
                            go rest
                                ({ path = sf.path
                                 , name = modName
                                 , file = file
                                 , isProofModule = importsProof
                                 , isProofLib = modName == "Proof"
                                 }
                                    :: acc
                                )
                                errs
    in
    go files [] []


lowerAllModules : List ParsedModule -> ( Program, List RawProofDecl, List ( String, LowerEnv, List Function ) )
lowerAllModules mods =
    let
        appMods =
            List.filter (\m -> not m.isProofModule && not m.isProofLib) mods

        proofMods =
            List.filter (\m -> m.isProofModule && not m.isProofLib) mods

        -- Build global module index (exported funcs, constructors, type names, record aliases)
        index =
            buildModuleIndex appMods

        -- Collect all ADT declarations into Program
        progWithTypes =
            List.foldl (addModuleTypes index) Elm.preludeProgram appMods

        -- Lower all app functions (and record alias constructors)
        ( progWithRawFuncs, appModEnvs ) =
            List.foldl
                (\m ( pAcc, envAcc ) ->
                    let
                        env =
                            makeLowerEnv m.name m.file.imports index

                        ( p2, funcs ) =
                            lowerAppModule env m.file pAcc
                    in
                    ( p2, envAcc ++ [ ( m.name, env, funcs ) ] )
                )
                ( progWithTypes, [] )
                appMods

        -- Compute conservative transitive structural totality to a fixed point:
        -- a function becomes `isTotal = True` ONLY when it is structurally
        -- terminating AND every other function it calls is ALREADY `isTotal = True`!
        progWithTotality =
            computeTotalityFixedPoint progWithRawFuncs

        -- Collect raw proof declarations from proof modules
        proofDecls =
            List.concatMap
                (\m ->
                    let
                        env =
                            makeLowerEnv m.name m.file.imports index
                    in
                    extractProofDecls m.name env m.file
                )
                proofMods
    in
    ( progWithTotality, proofDecls, appModEnvs )


buildModuleIndex : List ParsedModule -> ModuleIndex
buildModuleIndex mods =
    let
        preludeCtors =
            Dict.foldl
                (\tName tDecl ( arAcc, tyAcc ) ->
                    List.foldl
                        (\c ( a1, t1 ) ->
                            ( Dict.insert c.name c.arity a1
                            , Dict.insert c.name tName t1
                            )
                        )
                        ( arAcc, tyAcc )
                        tDecl.ctors
                )
                ( Dict.empty, Dict.empty )
                Elm.preludeProgram.types

        initIndex =
            { exportedFuncs =
                Dict.fromList
                    [ ( "Basics", [ "not", "identity", "always", "modBy", "negate" ] )
                    , ( "Tuple", [ "pair", "first", "second" ] )
                    , ( "Maybe", [ "withDefault", "map", "andThen", "map2", "map3" ] )
                    , ( "List"
                      , [ "append"
                        , "length"
                        , "map"
                        , "foldl"
                        , "foldr"
                        , "filter"
                        , "member"
                        , "isEmpty"
                        , "reverse"
                        , "all"
                        , "any"
                        , "filterMap"
                        , "concatMap"
                        , "head"
                        , "take"
                        , "drop"
                        , "map2"
                        , "indexedMap"
                        ]
                      )
                    , ( "Set", [ "empty", "singleton", "member", "insert", "remove", "union", "diff", "intersect", "isEmpty", "size", "fromList", "foldl" ] )
                    , ( "Dict", [ "empty", "singleton", "isEmpty", "toList", "get", "insert", "remove", "member", "values" ] )
                    , ( "Array", [ "empty", "length", "push", "get", "map" ] )
                    , ( "String", [ "length", "fromInt", "fromChar", "join" ] )
                    ]
            , ctorArity = Tuple.first preludeCtors
            , ctorType = Tuple.second preludeCtors
            , typeNames =
                Dict.fromList
                    [ ( "Bool", "Bool" )
                    , ( "List", "List" )
                    , ( "Maybe", "Maybe" )
                    , ( "Result", "Result" )
                    , ( "Order", "Order" )
                    , ( "Nat", "Nat" )
                    , ( "Int", "Int" )
                    , ( "String", "String" )
                    , ( "Char", "Char" )
                    ]
            , recordAliases = Dict.empty
            }
    in
    List.foldl
        (\m idx ->
            List.foldl
                (\(Node _ decl) acc ->
                    case decl of
                        FunctionDeclaration fn ->
                            let
                                fname =
                                    Node.value (Node.value fn.declaration).name

                                cur =
                                    Dict.get m.name acc.exportedFuncs |> Maybe.withDefault []
                            in
                            { acc | exportedFuncs = Dict.insert m.name (fname :: cur) acc.exportedFuncs }

                        CustomTypeDeclaration t ->
                            let
                                tShort =
                                    Node.value t.name

                                tFull =
                                    m.name ++ "." ++ tShort

                                ( ar2, ty2 ) =
                                    List.foldl
                                        (\(Node _ ctor) ( a1, ty1 ) ->
                                            let
                                                cName =
                                                    Node.value ctor.name
                                            in
                                            ( Dict.insert cName (List.length ctor.arguments) a1
                                            , Dict.insert cName tFull ty1
                                            )
                                        )
                                        ( acc.ctorArity, acc.ctorType )
                                        t.constructors
                            in
                            { acc
                                | ctorArity = ar2
                                , ctorType = ty2
                                , typeNames = Dict.insert tShort tFull acc.typeNames
                            }

                        AliasDeclaration al ->
                            let
                                alShort =
                                    Node.value al.name

                                alFull =
                                    m.name ++ "." ++ alShort
                            in
                            case Node.value al.typeAnnotation of
                                Record fields ->
                                    let
                                        fieldNames =
                                            List.map (\(Node _ ( Node _ fName, _ )) -> fName) fields

                                        cur =
                                            Dict.get m.name acc.exportedFuncs |> Maybe.withDefault []
                                    in
                                    { acc
                                        | exportedFuncs = Dict.insert m.name (alShort :: cur) acc.exportedFuncs
                                        , recordAliases = Dict.insert alFull fieldNames acc.recordAliases
                                    }

                                _ ->
                                    acc

                        _ ->
                            acc
                )
                idx
                m.file.declarations
        )
        initIndex
        mods


addModuleTypes : ModuleIndex -> ParsedModule -> Program -> Program
addModuleTypes _ mod_ prog =
    List.foldl
        (\(Node _ decl) pAcc ->
            case decl of
                CustomTypeDeclaration t ->
                    let
                        tShort =
                            Node.value t.name

                        tFull =
                            mod_.name ++ "." ++ tShort

                        ctors =
                            List.map
                                (\(Node _ vc) ->
                                    let
                                        cName =
                                            Node.value vc.name

                                        recFields =
                                            vc.arguments
                                                |> List.indexedMap Tuple.pair
                                                |> List.filterMap
                                                    (\( idx, Node _ ann ) ->
                                                        if isDirectTypeRef tShort ann then
                                                            Just idx

                                                        else
                                                            Nothing
                                                    )
                                    in
                                    { name = cName
                                    , arity = List.length vc.arguments
                                    , recFields = recFields
                                    }
                                )
                                t.constructors
                    in
                    Elm.addType { name = tFull, ctors = ctors } pAcc

                _ ->
                    pAcc
        )
        prog
        mod_.file.declarations


isDirectTypeRef : String -> TypeAnnotation -> Bool
isDirectTypeRef targetName ann =
    case ann of
        Typed (Node _ ( _, name )) args ->
            name
                == targetName
                || ((name == "List" || name == "Maybe" || name == "Array")
                        && List.any (\(Node _ a) -> isDirectTypeRef targetName a) args
                   )

        Tupled parts ->
            List.any (\(Node _ a) -> isDirectTypeRef targetName a) parts

        _ ->
            False


computeTotalityFixedPoint : Program -> Program
computeTotalityFixedPoint initProg =
    let
        allCalleesTotal prog fdecl =
            Elm.freeVars fdecl.body
                |> Set.remove fdecl.name
                |> Set.foldl
                    (\v acc ->
                        if not acc then
                            False

                        else
                            case Dict.get v prog.funcs of
                                Just callee ->
                                    callee.isTotal

                                Nothing ->
                                    True
                    )
                    True

        stepFix prog =
            let
                ( nextProg, changed ) =
                    Dict.foldl
                        (\fname fdecl ( pAcc, ch ) ->
                            if fdecl.isTotal then
                                ( pAcc, ch )

                            else if allCalleesTotal prog fdecl && Elm.isStructurallyTerminating prog fdecl then
                                ( Elm.addFunc { fdecl | isTotal = True } pAcc, True )

                            else
                                ( pAcc, ch )
                        )
                        ( prog, False )
                        prog.funcs
            in
            if changed then
                stepFix nextProg

            else
                nextProg
    in
    stepFix initProg


makeLowerEnv : String -> List (Node Import) -> ModuleIndex -> LowerEnv
makeLowerEnv modName imports index =
    let
        selfFuncs =
            Dict.get modName index.exportedFuncs
                |> Maybe.withDefault []
                |> List.foldl (\fn acc -> Dict.insert fn (modName ++ "." ++ fn) acc) Dict.empty

        preludeExposed =
            Dict.fromList
                [ ( "not", "Basics.not" )
                , ( "identity", "Basics.identity" )
                , ( "always", "Basics.always" )
                , ( "modBy", "Basics.modBy" )
                , ( "negate", "Basics.negate" )
                ]

        ( aliases, exposedFuncs, exposedTypes ) =
            List.foldl
                (\(Node _ imp) ( alAcc, fnAcc, tyAcc ) ->
                    let
                        targetMod =
                            String.join "." (Node.value imp.moduleName)

                        alAcc2 =
                            case imp.moduleAlias of
                                Just (Node _ alName) ->
                                    Dict.insert (String.join "." alName) targetMod alAcc

                                Nothing ->
                                    alAcc

                        ( fnAcc2, tyAcc2 ) =
                            case imp.exposingList of
                                Nothing ->
                                    ( fnAcc, tyAcc )

                                Just (Node _ (All _)) ->
                                    let
                                        fns =
                                            Dict.get targetMod index.exportedFuncs
                                                |> Maybe.withDefault []
                                                |> List.foldl (\f a -> Dict.insert f (targetMod ++ "." ++ f) a) fnAcc
                                    in
                                    ( fns, tyAcc )

                                Just (Node _ (Explicit items)) ->
                                    List.foldl
                                        (\(Node _ item) ( fa, ta ) ->
                                            case item of
                                                FunctionExpose f ->
                                                    ( Dict.insert f (targetMod ++ "." ++ f) fa, ta )

                                                TypeOrAliasExpose t ->
                                                    let
                                                        full =
                                                            targetMod ++ "." ++ t

                                                        fa2 =
                                                            if Dict.member full index.recordAliases then
                                                                Dict.insert t full fa

                                                            else
                                                                fa
                                                    in
                                                    ( fa2, Dict.insert t full ta )

                                                TypeExpose te ->
                                                    ( fa, Dict.insert te.name (targetMod ++ "." ++ te.name) ta )

                                                InfixExpose _ ->
                                                    ( fa, ta )
                                        )
                                        ( fnAcc, tyAcc )
                                        items
                    in
                    ( alAcc2, fnAcc2, tyAcc2 )
                )
                ( Dict.empty, Dict.union selfFuncs preludeExposed, Dict.empty )
                imports
    in
    { modName = modName
    , aliases = aliases
    , exposedFuncs = exposedFuncs
    , exposedTypes = exposedTypes
    , index = index
    , locals = Set.empty
    , lifted = []
    , counter = 0
    }


lowerAppModule : LowerEnv -> File -> Program -> ( Program, List Function )
lowerAppModule baseEnv file prog =
    List.foldl
        (\(Node _ decl) ( pAcc, fAcc ) ->
            case decl of
                AliasDeclaration al ->
                    let
                        alFull =
                            baseEnv.modName ++ "." ++ Node.value al.name
                    in
                    case Dict.get alFull baseEnv.index.recordAliases of
                        Just fields ->
                            let
                                recDecl =
                                    { name = alFull
                                    , params = fields
                                    , body = ERecord (List.map (\f -> ( f, EVar f )) fields)
                                    , isTotal = True
                                    }
                            in
                            ( Elm.addFunc recDecl pAcc, fAcc )

                        Nothing ->
                            ( pAcc, fAcc )

                FunctionDeclaration fn ->
                    let
                        impl =
                            Node.value fn.declaration

                        fullName =
                            baseEnv.modName ++ "." ++ Node.value impl.name

                        ( params, body, lifted ) =
                            lowerFuncImpl baseEnv fullName impl.arguments impl.expression

                        p2 =
                            List.foldl Elm.addFunc pAcc lifted
                                |> Elm.addFunc
                                    { name = fullName
                                    , params = params
                                    , body = body
                                    , isTotal = False
                                    }
                    in
                    ( p2, fAcc ++ [ fn ] )

                _ ->
                    ( pAcc, fAcc )
        )
        ( prog, [] )
        file.declarations


lowerFuncImpl : LowerEnv -> String -> List (Node SynPat.Pattern) -> Node Expression -> ( List String, Expr, List FuncDecl )
lowerFuncImpl baseEnv _ argNodes bodyNode =
    let
        ( params, wrappers, locals ) =
            lowerArgPatterns argNodes baseEnv.locals

        env1 =
            { baseEnv | locals = locals, lifted = [] }

        ( bodyExpr, env2 ) =
            lowerExpr env1 bodyNode

        wrappedBody =
            List.foldr (\wrap acc -> wrap acc) bodyExpr wrappers
    in
    ( params, wrappedBody, env2.lifted )


lowerArgPatterns : List (Node SynPat.Pattern) -> Set String -> ( List String, List (Expr -> Expr), Set String )
lowerArgPatterns argNodes initLocals =
    let
        go idx nodes pAcc wAcc locAcc =
            case nodes of
                [] ->
                    ( List.reverse pAcc, List.reverse wAcc, locAcc )

                (Node _ pat) :: rest ->
                    case unwrapPat pat of
                        SynPat.VarPattern v ->
                            go (idx + 1) rest (v :: pAcc) wAcc (Set.insert v locAcc)

                        SynPat.AllPattern ->
                            let
                                pName =
                                    "$p" ++ String.fromInt idx
                            in
                            go (idx + 1) rest (pName :: pAcc) wAcc (Set.insert pName locAcc)

                        SynPat.RecordPattern fieldNodes ->
                            let
                                pName =
                                    "$p" ++ String.fromInt idx

                                fieldNames =
                                    List.map Node.value fieldNodes

                                wrapper body =
                                    List.foldr
                                        (\f acc -> ELet f (EAccess (EVar pName) f) acc)
                                        body
                                        fieldNames

                                loc2 =
                                    List.foldl Set.insert (Set.insert pName locAcc) fieldNames
                            in
                            go (idx + 1) rest (pName :: pAcc) (wrapper :: wAcc) loc2

                        other ->
                            let
                                pName =
                                    "$p" ++ String.fromInt idx

                                loweredPat =
                                    lowerPattern other

                                wrapper body =
                                    ECase (EVar pName) [ ( loweredPat, body ) ]

                                loc2 =
                                    Set.union (patternBoundVars loweredPat) (Set.insert pName locAcc)
                            in
                            go (idx + 1) rest (pName :: pAcc) (wrapper :: wAcc) loc2
    in
    go 0 argNodes [] [] initLocals


unwrapPat : SynPat.Pattern -> SynPat.Pattern
unwrapPat pat =
    case pat of
        SynPat.ParenthesizedPattern (Node _ inner) ->
            unwrapPat inner

        _ ->
            pat


lowerPattern : SynPat.Pattern -> Pattern
lowerPattern pat =
    case pat of
        SynPat.AllPattern ->
            PWild

        SynPat.UnitPattern ->
            PUnit

        SynPat.CharPattern c ->
            PChar c

        SynPat.StringPattern s ->
            PString s

        SynPat.IntPattern n ->
            PInt n

        SynPat.HexPattern n ->
            PInt n

        SynPat.FloatPattern _ ->
            PWild

        SynPat.VarPattern v ->
            PVar v

        SynPat.ParenthesizedPattern (Node _ inner) ->
            lowerPattern inner

        SynPat.AsPattern (Node _ inner) (Node _ aliasName) ->
            PAs (lowerPattern inner) aliasName

        SynPat.UnConsPattern (Node _ h) (Node _ t) ->
            PCtor "::" [ lowerPattern h, lowerPattern t ]

        SynPat.ListPattern items ->
            List.foldr (\(Node _ p) acc -> PCtor "::" [ lowerPattern p, acc ]) (PCtor "[]" []) items

        SynPat.TuplePattern items ->
            case List.map (Node.value >> lowerPattern) items of
                [ a, b ] ->
                    PCtor "Pair" [ a, b ]

                [ a, b, c ] ->
                    PCtor "Triple" [ a, b, c ]

                _ ->
                    PWild

        SynPat.NamedPattern qref subPats ->
            if qref.name == "True" && List.isEmpty subPats then
                PBool True

            else if qref.name == "False" && List.isEmpty subPats then
                PBool False

            else
                PCtor qref.name (List.map (Node.value >> lowerPattern) subPats)

        SynPat.RecordPattern _ ->
            PWild


patternBoundVars : Pattern -> Set String
patternBoundVars pat =
    case pat of
        PVar x ->
            Set.singleton x

        PAs inner x ->
            Set.insert x (patternBoundVars inner)

        PCtor _ ps ->
            List.foldl (\p acc -> Set.union (patternBoundVars p) acc) Set.empty ps

        _ ->
            Set.empty


lowerExpr : LowerEnv -> Node Expression -> ( Expr, LowerEnv )
lowerExpr env (Node _ expr) =
    case expr of
        UnitExpr ->
            ( EUnit, env )

        Integer n ->
            ( EInt n, env )

        Hex n ->
            ( EInt n, env )

        Floatable _ ->
            ( EInt 0, env )

        Literal s ->
            ( EString s, env )

        CharLiteral c ->
            ( EChar c, env )

        Negation inner ->
            let
                ( e, env2 ) =
                    lowerExpr env inner
            in
            case e of
                EInt n ->
                    ( EInt (negate n), env2 )

                _ ->
                    ( EPrim PNeg [ e ], env2 )

        ParenthesizedExpression inner ->
            lowerExpr env inner

        FunctionOrValue modParts name ->
            ( lowerName env modParts name, env )

        PrefixOperator op ->
            ( lowerPrefixOp op, env )

        Operator op ->
            ( lowerPrefixOp op, env )

        RecordAccessFunction rawField ->
            let
                field =
                    if String.startsWith "." rawField then
                        String.dropLeft 1 rawField

                    else
                        rawField
            in
            ( ELam "$r" (EAccess (EVar "$r") field), env )

        RecordAccess recNode (Node _ field) ->
            let
                ( r, env2 ) =
                    lowerExpr env recNode
            in
            ( EAccess r field, env2 )

        RecordExpr setters ->
            let
                ( fields, env2 ) =
                    lowerSetters env setters
            in
            ( ERecord fields, env2 )

        RecordUpdateExpression (Node _ recName) setters ->
            let
                ( fields, env2 ) =
                    lowerSetters env setters
            in
            ( EUpdate (lowerName env [] recName) fields, env2 )

        ListExpr items ->
            let
                ( es, env2 ) =
                    lowerExprList env items
            in
            ( List.foldr (\x acc -> ECtor "::" [ x, acc ]) (ECtor "[]" []) es, env2 )

        TupledExpression items ->
            let
                ( es, env2 ) =
                    lowerExprList env items
            in
            case es of
                [ a, b ] ->
                    ( ECtor "Pair" [ a, b ], env2 )

                [ a, b, c ] ->
                    ( ECtor "Triple" [ a, b, c ], env2 )

                [ a ] ->
                    ( a, env2 )

                _ ->
                    ( EUnit, env2 )

        IfBlock cNode tNode fNode ->
            let
                ( c, env1 ) =
                    lowerExpr env cNode

                ( t, env2 ) =
                    lowerExpr env1 tNode

                ( f, env3 ) =
                    lowerExpr env2 fNode
            in
            ( EIf c t f, env3 )

        LambdaExpression lam ->
            let
                ( params, wrappers, locals2 ) =
                    lowerArgPatterns lam.args env.locals

                ( body, env2 ) =
                    lowerExpr { env | locals = locals2 } lam.expression

                wrapped =
                    List.foldr (\w acc -> w acc) body wrappers
            in
            ( List.foldr ELam wrapped params, { env2 | locals = env.locals } )

        CaseExpression cb ->
            let
                ( scrut, env1 ) =
                    lowerExpr env cb.expression

                ( arms, env2 ) =
                    List.foldl
                        (\( Node _ pat, rhsNode ) ( accArms, eAcc ) ->
                            case unwrapPat pat of
                                SynPat.RecordPattern fieldNodes ->
                                    let
                                        fieldNames =
                                            List.map Node.value fieldNodes

                                        tmp =
                                            "$rec"

                                        loc2 =
                                            List.foldl Set.insert (Set.insert tmp eAcc.locals) fieldNames

                                        ( rhs, eAcc2 ) =
                                            lowerExpr { eAcc | locals = loc2 } rhsNode

                                        wrapped =
                                            List.foldr (\f a -> ELet f (EAccess (EVar tmp) f) a) rhs fieldNames
                                    in
                                    ( accArms ++ [ ( PVar tmp, wrapped ) ], { eAcc2 | locals = eAcc.locals } )

                                other ->
                                    let
                                        lp =
                                            lowerPattern other

                                        loc2 =
                                            Set.union (patternBoundVars lp) eAcc.locals

                                        ( rhs, eAcc2 ) =
                                            lowerExpr { eAcc | locals = loc2 } rhsNode
                                    in
                                    ( accArms ++ [ ( lp, rhs ) ], { eAcc2 | locals = eAcc.locals } )
                        )
                        ( [], env1 )
                        cb.cases
            in
            ( ECase scrut arms, env2 )

        LetExpression lb ->
            lowerLetDecls env lb.declarations lb.expression

        OperatorApplication op _ lNode rNode ->
            let
                ( l, env1 ) =
                    lowerExpr env lNode

                ( r, env2 ) =
                    lowerExpr env1 rNode
            in
            ( lowerBinOp op l r, env2 )

        Application nodes ->
            case nodes of
                [] ->
                    ( EUnit, env )

                headNode :: argNodes ->
                    let
                        ( args, env1 ) =
                            lowerExprList env argNodes
                    in
                    case Node.value headNode of
                        FunctionOrValue modParts name ->
                            case resolveCtor env1 modParts name of
                                Just ( cName, arity ) ->
                                    ( applyCtor cName arity args, env1 )

                                Nothing ->
                                    if isModBy modParts name && List.length args == 2 then
                                        ( EPrim PModBy args, env1 )

                                    else if isStrLength modParts name && List.length args == 1 then
                                        ( EPrim PStrLen args, env1 )

                                    else
                                        let
                                            headExpr =
                                                lowerName env1 modParts name
                                        in
                                        ( List.foldl (\a f -> EApp f a) headExpr args, env1 )

                        _ ->
                            let
                                ( headExpr, env2 ) =
                                    lowerExpr env1 headNode
                            in
                            ( List.foldl (\a f -> EApp f a) headExpr args, env2 )

        GLSLExpression _ ->
            ( EUnit, env )


lowerLetDecls : LowerEnv -> List (Node LetDeclaration) -> Node Expression -> ( Expr, LowerEnv )
lowerLetDecls env decls bodyNode =
    case decls of
        [] ->
            lowerExpr env bodyNode

        (Node _ decl) :: rest ->
            case decl of
                LetDestructuring (Node _ pat) rhsNode ->
                    let
                        ( rhs, env1 ) =
                            lowerExpr env rhsNode
                    in
                    case unwrapPat pat of
                        SynPat.VarPattern v ->
                            let
                                ( restExpr, env2 ) =
                                    lowerLetDecls { env1 | locals = Set.insert v env1.locals } rest bodyNode
                            in
                            ( ELet v rhs restExpr, { env2 | locals = env.locals } )

                        SynPat.RecordPattern fieldNodes ->
                            let
                                tmp =
                                    "$rec" ++ String.fromInt env1.counter

                                fieldNames =
                                    List.map Node.value fieldNodes

                                loc2 =
                                    List.foldl Set.insert (Set.insert tmp env1.locals) fieldNames

                                ( restExpr, env2 ) =
                                    lowerLetDecls { env1 | locals = loc2, counter = env1.counter + 1 } rest bodyNode

                                wrapped =
                                    List.foldr (\f acc -> ELet f (EAccess (EVar tmp) f) acc) restExpr fieldNames
                            in
                            ( ELet tmp rhs wrapped, { env2 | locals = env.locals } )

                        other ->
                            let
                                lp =
                                    lowerPattern other

                                loc2 =
                                    Set.union (patternBoundVars lp) env1.locals

                                ( restExpr, env2 ) =
                                    lowerLetDecls { env1 | locals = loc2 } rest bodyNode
                            in
                            ( ECase rhs [ ( lp, restExpr ) ], { env2 | locals = env.locals } )

                LetFunction fn ->
                    let
                        impl =
                            Node.value fn.declaration

                        fname =
                            Node.value impl.name

                        ( params, wrappers, paramLocals ) =
                            lowerArgPatterns impl.arguments (Set.insert fname env.locals)

                        ( fnBody, env1 ) =
                            lowerExpr { env | locals = paramLocals } impl.expression

                        wrappedBody =
                            List.foldr (\w acc -> w acc) fnBody wrappers

                        isSelfRec =
                            Set.member fname (Elm.freeVars wrappedBody)
                    in
                    if isSelfRec then
                        -- Lambda-lift recursive local helper into top-level FuncDecl
                        let
                            captured =
                                Set.diff (Elm.freeVars wrappedBody) (Set.fromList (fname :: params))
                                    |> Set.filter (\v -> Set.member v env.locals)
                                    |> Set.toList

                            liftedName =
                                env.modName ++ ".$let_" ++ fname ++ "_" ++ String.fromInt env1.counter

                            callSelf =
                                List.foldl (\c acc -> EApp acc (EVar c)) (EVar liftedName) captured

                            liftedBody =
                                Elm.subst fname callSelf wrappedBody

                            liftedDecl =
                                { name = liftedName
                                , params = captured ++ params
                                , body = liftedBody
                                , isTotal = False
                                }

                            env2 =
                                { env1
                                    | locals = Set.insert fname env.locals
                                    , lifted = liftedDecl :: env1.lifted
                                    , counter = env1.counter + 1
                                }

                            ( restExpr, env3 ) =
                                lowerLetDecls env2 rest bodyNode
                        in
                        ( ELet fname callSelf restExpr, { env3 | locals = env.locals } )

                    else
                        let
                            rhs =
                                List.foldr ELam wrappedBody params

                            ( restExpr, env2 ) =
                                lowerLetDecls { env1 | locals = Set.insert fname env.locals } rest bodyNode
                        in
                        ( ELet fname rhs restExpr, { env2 | locals = env.locals } )


lowerSetters : LowerEnv -> List (Node Syn.RecordSetter) -> ( List ( String, Expr ), LowerEnv )
lowerSetters env setters =
    List.foldl
        (\(Node _ ( Node _ k, vNode )) ( acc, eAcc ) ->
            let
                ( v, eAcc2 ) =
                    lowerExpr eAcc vNode
            in
            ( acc ++ [ ( k, v ) ], eAcc2 )
        )
        ( [], env )
        setters


lowerExprList : LowerEnv -> List (Node Expression) -> ( List Expr, LowerEnv )
lowerExprList env nodes =
    List.foldl
        (\n ( acc, eAcc ) ->
            let
                ( e, eAcc2 ) =
                    lowerExpr eAcc n
            in
            ( acc ++ [ e ], eAcc2 )
        )
        ( [], env )
        nodes


resolveModPrefix : LowerEnv -> List String -> String
resolveModPrefix env modParts =
    let
        joined =
            String.join "." modParts
    in
    Dict.get joined env.aliases |> Maybe.withDefault joined


resolveCtor : LowerEnv -> List String -> String -> Maybe ( String, Int )
resolveCtor env modParts name =
    if String.isEmpty name then
        Nothing

    else
        let
            firstChar =
                String.uncons name |> Maybe.map Tuple.first |> Maybe.withDefault 'a'
        in
        if Char.isUpper firstChar then
            let
                resolvedMod =
                    if List.isEmpty modParts then
                        env.modName

                    else
                        resolveModPrefix env modParts

                recordKey =
                    resolvedMod ++ "." ++ name
            in
            if Dict.member recordKey env.index.recordAliases then
                Nothing

            else
                case Dict.get name env.index.ctorArity of
                    Just arity ->
                        Just ( name, arity )

                    Nothing ->
                        Nothing

        else
            Nothing


applyCtor : String -> Int -> List Expr -> Expr
applyCtor name arity args =
    let
        given =
            List.length args
    in
    if given == arity then
        if name == "True" && arity == 0 then
            EBool True

        else if name == "False" && arity == 0 then
            EBool False

        else
            ECtor name args

    else if given < arity then
        let
            missing =
                List.range 0 (arity - given - 1)
                    |> List.map (\i -> "$c" ++ String.fromInt i)

            fullArgs =
                args ++ List.map EVar missing
        in
        List.foldr ELam (ECtor name fullArgs) missing

    else
        let
            needed =
                List.take arity args

            extra =
                List.drop arity args
        in
        List.foldl (\a f -> EApp f a) (ECtor name needed) extra


lowerName : LowerEnv -> List String -> String -> Expr
lowerName env modParts name =
    if List.isEmpty modParts then
        if Set.member name env.locals then
            EVar name

        else if name == "True" then
            EBool True

        else if name == "False" then
            EBool False

        else
            case resolveCtor env [] name of
                Just ( cName, arity ) ->
                    applyCtor cName arity []

                Nothing ->
                    case Dict.get name env.exposedFuncs of
                        Just full ->
                            EVar full

                        Nothing ->
                            EVar name

    else
        let
            resolvedMod =
                resolveModPrefix env modParts
        in
        case resolveCtor env modParts name of
            Just ( cName, arity ) ->
                applyCtor cName arity []

            Nothing ->
                EVar (resolvedMod ++ "." ++ name)


isModBy : List String -> String -> Bool
isModBy modParts name =
    name == "modBy" && (List.isEmpty modParts || modParts == [ "Basics" ])


isStrLength : List String -> String -> Bool
isStrLength modParts name =
    name == "length" && modParts == [ "String" ]


lowerBinOp : String -> Expr -> Expr -> Expr
lowerBinOp op l r =
    case op of
        "|>" ->
            EApp r l

        "<|" ->
            EApp l r

        ">>" ->
            ELam "$x" (EApp r (EApp l (EVar "$x")))

        "<<" ->
            ELam "$x" (EApp l (EApp r (EVar "$x")))

        "::" ->
            ECtor "::" [ l, r ]

        "++" ->
            EPrim PAppend [ l, r ]

        "+" ->
            EPrim PAdd [ l, r ]

        "-" ->
            EPrim PSub [ l, r ]

        "*" ->
            EPrim PMul [ l, r ]

        "//" ->
            EPrim PIntDiv [ l, r ]

        "==" ->
            EPrim PEq [ l, r ]

        "/=" ->
            EPrim PNot [ EPrim PEq [ l, r ] ]

        "<" ->
            EPrim PLt [ l, r ]

        "<=" ->
            EPrim PLe [ l, r ]

        ">" ->
            EPrim PGt [ l, r ]

        ">=" ->
            EPrim PGe [ l, r ]

        "&&" ->
            EPrim PAnd [ l, r ]

        "||" ->
            EPrim POr [ l, r ]

        _ ->
            EApp (EApp (EVar op) l) r


lowerPrefixOp : String -> Expr
lowerPrefixOp op =
    ELam "$a" (ELam "$b" (lowerBinOp op (EVar "$a") (EVar "$b")))



-- PROOF DECLARATION EXTRACTION


extractProofDecls : String -> LowerEnv -> File -> List RawProofDecl
extractProofDecls modName env file =
    List.filterMap
        (\(Node _ decl) ->
            case decl of
                FunctionDeclaration fn ->
                    let
                        impl =
                            Node.value fn.declaration

                        paramNames =
                            List.indexedMap
                                (\i (Node _ p) ->
                                    case unwrapPat p of
                                        SynPat.VarPattern v ->
                                            v

                                        _ ->
                                            "$p" ++ String.fromInt i
                                )
                                impl.arguments

                        ( argTypes, retIsProof ) =
                            case fn.signature of
                                Just (Node _ sig) ->
                                    extractSignatureInfo env (Node.value sig.typeAnnotation)

                                Nothing ->
                                    ( [], bodyLooksLikeProof env (Node.value impl.expression) )

                        paramTypes =
                            List.map2 Tuple.pair paramNames argTypes
                                |> List.filterMap (\( p, mt ) -> Maybe.map (\t -> ( p, t )) mt)
                                |> Dict.fromList
                    in
                    if retIsProof then
                        Just
                            { modName = modName
                            , env = env
                            , func = fn
                            , paramNames = paramNames
                            , paramTypes = paramTypes
                            , isProofReturn = True
                            }

                    else
                        Nothing

                _ ->
                    Nothing
        )
        file.declarations


extractSignatureInfo : LowerEnv -> TypeAnnotation -> ( List (Maybe String), Bool )
extractSignatureInfo env ann =
    let
        go a acc =
            case a of
                FunctionTypeAnnotation (Node _ arg) (Node _ rest) ->
                    go rest (resolveAnnType env arg :: acc)

                Typed (Node _ ( _, "Proof" )) [] ->
                    ( List.reverse acc, True )

                _ ->
                    ( List.reverse acc, False )
    in
    go ann []


resolveAnnType : LowerEnv -> TypeAnnotation -> Maybe String
resolveAnnType env ann =
    case ann of
        Typed (Node _ ( modParts, name )) _ ->
            if List.isEmpty modParts then
                case Dict.get name env.exposedTypes of
                    Just full ->
                        Just full

                    Nothing ->
                        Dict.get name env.index.typeNames

            else
                Just (resolveModPrefix env modParts ++ "." ++ name)

        _ ->
            Nothing


bodyLooksLikeProof : LowerEnv -> Expression -> Bool
bodyLooksLikeProof env expr =
    case unwrapExpr expr of
        Application ((Node _ (FunctionOrValue modParts name)) :: _) ->
            isProofHead env modParts name

        CaseExpression _ ->
            True

        _ ->
            False


isProofHead : LowerEnv -> List String -> String -> Bool
isProofHead env modParts name =
    let
        inProofMod =
            if List.isEmpty modParts then
                True

            else
                resolveModPrefix env modParts == "Proof"
    in
    inProofMod
        && List.member name
            [ "claim"
            , "when"
            , "assume"
            , "requires"
            , "terminatesBy"
            , "trivial"
            ]


unwrapExpr : Expression -> Expression
unwrapExpr expr =
    case expr of
        ParenthesizedExpression (Node _ inner) ->
            unwrapExpr inner

        _ ->
            expr



-- PASS 1: MEASURED TERMINATION (`terminatesBy`)


processMeasures : { requireSpec : Bool } -> Program -> List RawProofDecl -> ( Program, List ProofResult )
processMeasures _ initProg decls =
    List.foldl
        (\decl ( pAcc, resAcc ) ->
            let
                impl =
                    Node.value decl.func.declaration

                declName =
                    Node.value impl.name
            in
            case matchProofCall decl.env "terminatesBy" (Node.value impl.expression) of
                Just [ callNode, measureNode ] ->
                    let
                        envWithParams =
                            { decl | env = setLocals (Set.fromList decl.paramNames) decl.env }.env

                        ( callExpr, _ ) =
                            lowerExpr envWithParams callNode

                        ( rawMeasure, _ ) =
                            lowerExpr envWithParams measureNode

                        ( headExpr, callArgs ) =
                            unrollApp callExpr
                    in
                    case headExpr of
                        EVar targetFuncName ->
                            case Dict.get targetFuncName pAcc.funcs of
                                Nothing ->
                                    ( pAcc
                                    , resAcc
                                        ++ [ failResult decl.modName declName "measure" targetFuncName ("Unknown function: " ++ targetFuncName) ]
                                    )

                                Just targetFunc ->
                                    let
                                        -- Re-index measure expression onto targetFunc.params
                                        paramPairs =
                                            List.map2
                                                (\arg pName ->
                                                    case arg of
                                                        EVar v ->
                                                            Just ( v, EVar pName )

                                                        _ ->
                                                            Nothing
                                                )
                                                callArgs
                                                targetFunc.params
                                                |> List.filterMap identity

                                        measureExpr =
                                            Elm.substMany paramPairs rawMeasure
                                    in
                                    case Spec.measureObligations pAcc targetFuncName measureExpr of
                                        Nothing ->
                                            ( pAcc
                                            , resAcc
                                                ++ [ failResult decl.modName
                                                        declName
                                                        "measure"
                                                        targetFuncName
                                                        ("Cannot certify termination measure for " ++ targetFuncName ++ " (check for mutual recursion, self-reference in measure, or partial self-call)")
                                                   ]
                                            )

                                        Just obligations ->
                                            case proveMeasureObligations pAcc obligations of
                                                Err msg ->
                                                    ( pAcc
                                                    , resAcc
                                                        ++ [ failResult decl.modName declName "measure" (targetFuncName ++ " by " ++ Elm.exprToString measureExpr) msg ]
                                                    )

                                                Ok ( thms, totalNodes, totalSpecSteps ) ->
                                                    case Spec.admitMeasured pAcc targetFuncName measureExpr thms of
                                                        Nothing ->
                                                            ( pAcc
                                                            , resAcc
                                                                ++ [ failResult decl.modName declName "measure" targetFuncName "Spec.admitMeasured rejected measure theorems" ]
                                                            )

                                                        Just nextProg ->
                                                            ( nextProg
                                                            , resAcc
                                                                ++ [ { moduleName = decl.modName
                                                                     , name = declName
                                                                     , kind = "measure"
                                                                     , goal = targetFuncName ++ " terminatesBy " ++ Elm.exprToString measureExpr
                                                                     , passed = True
                                                                     , specVerified = True
                                                                     , certificate = Nothing
                                                                     , nodeCount = totalNodes
                                                                     , specStepCount = totalSpecSteps
                                                                     , message = "Certified total via Spec.admitMeasured (" ++ String.fromInt (List.length obligations) ++ " call obligation(s))"
                                                                     }
                                                                   ]
                                                            )

                        _ ->
                            ( pAcc
                            , resAcc
                                ++ [ failResult decl.modName declName "measure" "" "terminatesBy first argument must be a function call" ]
                            )

                _ ->
                    ( pAcc, resAcc )
        )
        ( initProg, [] )
        decls


proveMeasureObligations : Program -> List Formula -> Result String ( List Theorem, Int, Int )
proveMeasureObligations prog obligations =
    let
        go remaining accThms nodesAcc specAcc =
            case remaining of
                [] ->
                    Ok ( List.reverse accThms, nodesAcc, specAcc )

                goal :: rest ->
                    let
                        ctx =
                            { prog = prog
                            , lemmas = Dict.empty
                            , hyps = []
                            , paramTypes = Dict.empty
                            , selfName = ""
                            , selfParams = []
                            , ihVar = Nothing
                            , ihFormula = Nothing
                            }
                    in
                    case runGoalProof prog goal (proveFormulaAuto 2 ctx goal) of
                        Err err ->
                            Err ("Failed termination obligation: " ++ Spec.formulaToString goal ++ " (" ++ errorToString err ++ ")")

                        Ok cert ->
                            if not (Check.accept prog goal cert) then
                                Err ("Check.accept rejected measure certificate for: " ++ Spec.formulaToString goal)

                            else
                                case Check.expandToSpec prog cert of
                                    Nothing ->
                                        Err ("expandToSpec failed for measure obligation: " ++ Spec.formulaToString goal)

                                    Just specSteps ->
                                        case Spec.replaySteps prog specSteps of
                                            Nothing ->
                                                Err ("Spec.replaySteps rejected measure obligation: " ++ Spec.formulaToString goal)

                                            Just thm ->
                                                if List.isEmpty (Spec.assumptionsOf thm) && Spec.conclusionOf thm == goal then
                                                    go rest (thm :: accThms) (nodesAcc + List.length cert.nodes) (specAcc + List.length specSteps)

                                                else
                                                    Err ("Spec.Theorem mismatch on measure obligation: " ++ Spec.formulaToString goal)
    in
    go obligations [] 0 0



-- PASS 2: THEOREM PROOFS


processTheorems : { requireSpec : Bool } -> Program -> List RawProofDecl -> ( List ProofResult, Dict String VerifiedLemma )
processTheorems opts prog decls =
    List.foldl
        (\decl ( resAcc, lemAcc ) ->
            let
                impl =
                    Node.value decl.func.declaration

                declName =
                    Node.value impl.name

                bodyExpr =
                    Node.value impl.expression
            in
            if isMeasureOrRequires decl.env bodyExpr then
                ( resAcc, lemAcc )

            else
                let
                    envWithParams =
                        setLocals (Set.fromList decl.paramNames) decl.env

                    fullLemmaName =
                        decl.modName ++ "." ++ declName
                in
                case extractTopGoal envWithParams decl.paramNames bodyExpr of
                    Err msg ->
                        ( resAcc ++ [ failResult decl.modName declName "theorem" "" msg ], lemAcc )

                    Ok ( innerGoal, fullGoal ) ->
                        let
                            ctx =
                                { prog = prog
                                , lemmas = lemAcc
                                , hyps = []
                                , paramTypes = decl.paramTypes
                                , selfName = declName
                                , selfParams = decl.paramNames
                                , ihVar = Nothing
                                , ihFormula = Nothing
                                }
                        in
                        case buildTopTheorem opts ctx envWithParams decl.paramNames innerGoal fullGoal bodyExpr of
                            Err err ->
                                ( resAcc
                                    ++ [ failResult decl.modName
                                            declName
                                            "theorem"
                                            (Spec.formulaToString fullGoal)
                                            (errorToString err)
                                       ]
                                , lemAcc
                                )

                            Ok ( cert, specOk, specCount ) ->
                                let
                                    lemma =
                                        { name = fullLemmaName
                                        , formula = fullGoal
                                        , certificate = cert
                                        }

                                    lemAcc2 =
                                        lemAcc
                                            |> Dict.insert fullLemmaName lemma
                                            |> Dict.insert declName lemma

                                    res =
                                        { moduleName = decl.modName
                                        , name = declName
                                        , kind = "theorem"
                                        , goal = Spec.formulaToString fullGoal
                                        , passed = True
                                        , specVerified = specOk
                                        , certificate = Just cert
                                        , nodeCount = List.length cert.nodes
                                        , specStepCount = specCount
                                        , message =
                                            if specOk then
                                                "Verified by Check.accept + Spec.replaySteps"

                                            else
                                                "Verified by Check.accept"
                                        }
                                in
                                ( resAcc ++ [ res ], lemAcc2 )
        )
        ( [], Dict.empty )
        decls


isMeasureOrRequires : LowerEnv -> Expression -> Bool
isMeasureOrRequires env expr =
    case matchProofCall env "terminatesBy" expr of
        Just _ ->
            True

        Nothing ->
            case matchProofCall env "requires" expr of
                Just _ ->
                    True

                Nothing ->
                    False


extractTopGoal : LowerEnv -> List String -> Expression -> Result String ( Formula, Formula )
extractTopGoal env params expr =
    extractProofFormula env expr
        |> Result.map
            (\inner ->
                let
                    full =
                        List.foldr FForAll inner params
                in
                ( inner, full )
            )


extractProofFormula : LowerEnv -> Expression -> Result String Formula
extractProofFormula env rawExpr =
    let
        expr =
            unwrapExpr rawExpr
    in
    case matchProofCall env "claim" expr of
        Just [ propNode, _ ] ->
            lowerProp env propNode

        _ ->
            case matchProofCall env "when" expr of
                Just [ condNode, innerNode ] ->
                    let
                        ( condExpr, _ ) =
                            lowerExpr env condNode
                    in
                    extractProofFormula env (Node.value innerNode)
                        |> Result.map (\inner -> FImplies (FEq condExpr (EBool True)) inner)

                _ ->
                    case matchProofCall env "assume" expr of
                        Just [ propNode, innerNode ] ->
                            Result.map2 FImplies
                                (lowerProp env propNode)
                                (extractProofFormula env (Node.value innerNode))

                        _ ->
                            case expr of
                                CaseExpression cb ->
                                    extractCaseGoal env cb

                                _ ->
                                    Err "Proof body must be built from claim, when, assume, or case"


extractCaseGoal : LowerEnv -> Syn.CaseBlock -> Result String Formula
extractCaseGoal env cb =
    let
        ( scrutExpr, _ ) =
            lowerExpr env cb.expression
    in
    case scrutExpr of
        EVar scrutVar ->
            let
                branchGoalsResult =
                    List.foldr
                        (\( Node _ pat, rhsNode ) acc ->
                            let
                                lp =
                                    lowerPattern pat

                                ( patExpr, patVars ) =
                                    lowerPatternToExpr lp

                                env2 =
                                    setLocals (Set.union env.locals (Set.fromList patVars)) env
                            in
                            Result.map2
                                (\g rest -> ( patExpr, g ) :: rest)
                                (extractProofFormula env2 (Node.value rhsNode))
                                acc
                        )
                        (Ok [])
                        cb.cases
            in
            branchGoalsResult
                |> Result.andThen
                    (\branches ->
                        case branches of
                            [] ->
                                Err "Empty case expression in proof"

                            [ ( patExpr, g ) ] ->
                                Ok (abstractExprInFormula scrutVar patExpr g)

                            ( pat1, g1 ) :: rest ->
                                let
                                    inferred =
                                        antiUnifyBranchGoals scrutVar pat1 g1 rest
                                in
                                Ok inferred
                    )

        _ ->
            case cb.cases of
                ( _, rhsNode ) :: _ ->
                    extractProofFormula env (Node.value rhsNode)

                [] ->
                    Err "Empty case expression in proof"


lowerPatternToExpr : Pattern -> ( Expr, List String )
lowerPatternToExpr pat =
    case pat of
        PWild ->
            ( EVar "_w", [ "_w" ] )

        PVar x ->
            ( EVar x, [ x ] )

        PInt n ->
            ( EInt n, [] )

        PBool b ->
            ( EBool b, [] )

        PString s ->
            ( EString s, [] )

        PChar c ->
            ( EChar c, [] )

        PUnit ->
            ( EUnit, [] )

        PAs inner x ->
            let
                ( e, vs ) =
                    lowerPatternToExpr inner
            in
            ( e, x :: vs )

        PCtor c ps ->
            let
                ( es, vs ) =
                    List.foldr
                        (\p ( ea, va ) ->
                            let
                                ( e1, v1 ) =
                                    lowerPatternToExpr p
                            in
                            ( e1 :: ea, v1 ++ va )
                        )
                        ( [], [] )
                        ps
            in
            ( ECtor c es, vs )


antiUnifyBranchGoals : String -> Expr -> Formula -> List ( Expr, Formula ) -> Formula
antiUnifyBranchGoals varName pat1 g1 rest =
    case rest of
        [] ->
            abstractExprInFormula varName pat1 g1

        ( pat2, g2 ) :: _ ->
            antiUnifyFormula varName pat1 pat2 g1 g2


antiUnifyFormula : String -> Expr -> Expr -> Formula -> Formula -> Formula
antiUnifyFormula v p1 p2 f1 f2 =
    case ( f1, f2 ) of
        ( FEq a1 b1, FEq a2 b2 ) ->
            FEq (antiUnifyExpr v p1 p2 a1 a2) (antiUnifyExpr v p1 p2 b1 b2)

        ( FEval a1 b1, FEval a2 b2 ) ->
            FEval (antiUnifyExpr v p1 p2 a1 a2) (antiUnifyExpr v p1 p2 b1 b2)

        ( FNot x1, FNot x2 ) ->
            FNot (antiUnifyFormula v p1 p2 x1 x2)

        ( FAnd a1 b1, FAnd a2 b2 ) ->
            FAnd (antiUnifyFormula v p1 p2 a1 a2) (antiUnifyFormula v p1 p2 b1 b2)

        ( FOr a1 b1, FOr a2 b2 ) ->
            FOr (antiUnifyFormula v p1 p2 a1 a2) (antiUnifyFormula v p1 p2 b1 b2)

        ( FImplies a1 b1, FImplies a2 b2 ) ->
            FImplies (antiUnifyFormula v p1 p2 a1 a2) (antiUnifyFormula v p1 p2 b1 b2)

        ( FForAll x1 b1, FForAll x2 b2 ) ->
            if x1 == x2 then
                FForAll x1 (antiUnifyFormula v p1 p2 b1 b2)

            else
                f1

        ( FExists x1 b1, FExists x2 b2 ) ->
            if x1 == x2 then
                FExists x1 (antiUnifyFormula v p1 p2 b1 b2)

            else
                f1

        _ ->
            f1


antiUnifyExpr : String -> Expr -> Expr -> Expr -> Expr -> Expr
antiUnifyExpr v p1 p2 e1 e2 =
    if e1 == p1 && e2 == p2 then
        EVar v

    else if e1 == EVar v && e2 == EVar v then
        EVar v

    else
        case ( e1, e2 ) of
            ( ECtor c1 as1, ECtor c2 as2 ) ->
                if c1 == c2 && List.length as1 == List.length as2 then
                    ECtor c1 (List.map2 (antiUnifyExpr v p1 p2) as1 as2)

                else
                    EVar v

            ( EApp f1 a1, EApp f2 a2 ) ->
                EApp (antiUnifyExpr v p1 p2 f1 f2) (antiUnifyExpr v p1 p2 a1 a2)

            ( EPrim op1 as1, EPrim op2 as2 ) ->
                if op1 == op2 && List.length as1 == List.length as2 then
                    EPrim op1 (List.map2 (antiUnifyExpr v p1 p2) as1 as2)

                else
                    EVar v

            ( EIf c1 t1 f1_, EIf c2 t2 f2_ ) ->
                EIf (antiUnifyExpr v p1 p2 c1 c2) (antiUnifyExpr v p1 p2 t1 t2) (antiUnifyExpr v p1 p2 f1_ f2_)

            ( EAccess r1 fld1, EAccess r2 fld2 ) ->
                if fld1 == fld2 then
                    EAccess (antiUnifyExpr v p1 p2 r1 r2) fld1

                else
                    EVar v

            ( ERecord fs1, ERecord fs2 ) ->
                if List.length fs1 == List.length fs2 then
                    ERecord (List.map2 (\( k1, v1 ) ( _, v2 ) -> ( k1, antiUnifyExpr v p1 p2 v1 v2 )) fs1 fs2)

                else
                    EVar v

            _ ->
                if e1 == e2 then
                    e1

                else
                    EVar v


abstractExprInFormula : String -> Expr -> Formula -> Formula
abstractExprInFormula v patExpr formula =
    let
        repExpr e =
            if e == patExpr then
                EVar v

            else
                case e of
                    ECtor c args ->
                        ECtor c (List.map repExpr args)

                    EApp f a ->
                        EApp (repExpr f) (repExpr a)

                    EPrim op args ->
                        EPrim op (List.map repExpr args)

                    EIf c t f ->
                        EIf (repExpr c) (repExpr t) (repExpr f)

                    EAccess r fld ->
                        EAccess (repExpr r) fld

                    ERecord fs ->
                        ERecord (List.map (\( k, val ) -> ( k, repExpr val )) fs)

                    _ ->
                        e
    in
    case formula of
        FTrue ->
            FTrue

        FFalse ->
            FFalse

        FEq a b ->
            FEq (repExpr a) (repExpr b)

        FEval a b ->
            FEval (repExpr a) (repExpr b)

        FNot p ->
            FNot (abstractExprInFormula v patExpr p)

        FAnd p q ->
            FAnd (abstractExprInFormula v patExpr p) (abstractExprInFormula v patExpr q)

        FOr p q ->
            FOr (abstractExprInFormula v patExpr p) (abstractExprInFormula v patExpr q)

        FImplies p q ->
            FImplies (abstractExprInFormula v patExpr p) (abstractExprInFormula v patExpr q)

        FForAll x p ->
            if x == v then
                formula

            else
                FForAll x (abstractExprInFormula v patExpr p)

        FExists x p ->
            if x == v then
                formula

            else
                FExists x (abstractExprInFormula v patExpr p)


lowerProp : LowerEnv -> Node Expression -> Result String Formula
lowerProp env (Node _ raw) =
    let
        expr =
            unwrapExpr raw
    in
    case matchProofCall env "equal" expr of
        Just [ aNode, bNode ] ->
            let
                ( a, _ ) =
                    lowerExpr env aNode

                ( b, _ ) =
                    lowerExpr env bNode
            in
            Ok (FEq a b)

        _ ->
            case matchProofCall env "evaluates" expr of
                Just [ aNode, bNode ] ->
                    let
                        ( a, _ ) =
                            lowerExpr env aNode

                        ( b, _ ) =
                            lowerExpr env bNode
                    in
                    Ok (FEval a b)

                _ ->
                    case matchProofCall env "true" expr of
                        Just [] ->
                            Ok FTrue

                        _ ->
                            case matchProofCall env "false" expr of
                                Just [] ->
                                    Ok FFalse

                                _ ->
                                    case matchProofCall env "not" expr of
                                        Just [ pNode ] ->
                                            Result.map FNot (lowerProp env pNode)

                                        _ ->
                                            case matchProofCall env "and" expr of
                                                Just [ pNode, qNode ] ->
                                                    Result.map2 FAnd (lowerProp env pNode) (lowerProp env qNode)

                                                _ ->
                                                    case matchProofCall env "or" expr of
                                                        Just [ pNode, qNode ] ->
                                                            Result.map2 FOr (lowerProp env pNode) (lowerProp env qNode)

                                                        _ ->
                                                            case matchProofCall env "implies" expr of
                                                                Just [ pNode, qNode ] ->
                                                                    Result.map2 FImplies (lowerProp env pNode) (lowerProp env qNode)

                                                                _ ->
                                                                    case matchProofCall env "forAll" expr of
                                                                        Just [ lamNode ] ->
                                                                            case unwrapExpr (Node.value lamNode) of
                                                                                LambdaExpression lam ->
                                                                                    lowerQuantifier env FForAll lam

                                                                                _ ->
                                                                                    Err "forAll expects a lambda expression"

                                                                        _ ->
                                                                            case matchProofCall env "exists" expr of
                                                                                Just [ lamNode ] ->
                                                                                    case unwrapExpr (Node.value lamNode) of
                                                                                        LambdaExpression lam ->
                                                                                            lowerQuantifier env FExists lam

                                                                                        _ ->
                                                                                            Err "exists expects a lambda expression"

                                                                                _ ->
                                                                                    Err "Expected a Proof.Prop combinator (equal, evaluates, true, false, not, and, or, implies, forAll, exists)"


lowerQuantifier : LowerEnv -> (String -> Formula -> Formula) -> Syn.Lambda -> Result String Formula
lowerQuantifier env ctor lam =
    let
        vars =
            List.indexedMap
                (\i (Node _ p) ->
                    case unwrapPat p of
                        SynPat.VarPattern v ->
                            v

                        _ ->
                            "$q" ++ String.fromInt i
                )
                lam.args

        env2 =
            setLocals (Set.union env.locals (Set.fromList vars)) env
    in
    lowerProp env2 lam.expression
        |> Result.map (\body -> List.foldr ctor body vars)


matchProofCall : LowerEnv -> String -> Expression -> Maybe (List (Node Expression))
matchProofCall env expected raw =
    case unwrapExpr raw of
        FunctionOrValue modParts name ->
            if name == expected && isProofQualifier env modParts then
                Just []

            else
                Nothing

        Application ((Node _ (FunctionOrValue modParts name)) :: args) ->
            if name == expected && isProofQualifier env modParts then
                Just args

            else
                Nothing

        _ ->
            Nothing


isProofQualifier : LowerEnv -> List String -> Bool
isProofQualifier env modParts =
    List.isEmpty modParts || resolveModPrefix env modParts == "Proof"


setLocals : Set String -> LowerEnv -> LowerEnv
setLocals locs env =
    { env | locals = locs }



-- PROOF ELABORATION -> CHECK.CERTIFICATE + SPEC.REPLAYSTEPS


buildTopTheorem :
    { requireSpec : Bool }
    -> ProofCtx
    -> LowerEnv
    -> List String
    -> Formula
    -> Formula
    -> Expression
    -> Result ProofError ( Certificate, Bool, Int )
buildTopTheorem opts ctx env params innerGoal fullGoal bodyExpr =
    let
        run b0 =
            -- If body is a top-level `case x of ...` over a parameter, elaborate via NInduct/NBoolCases directly
            case unwrapExpr bodyExpr of
                CaseExpression cb ->
                    elaborateTopCase ctx env params innerGoal cb b0

                _ ->
                    elaborateProofExpr ctx env innerGoal bodyExpr b0
                        |> Result.andThen
                            (\( innerIdx, b1 ) ->
                                wrapForAlls params innerIdx b1
                            )
    in
    case run (emptyBuilder ctx.prog) of
        Err err ->
            Err err

        Ok ( _, finalB ) ->
            let
                cert =
                    { goal = fullGoal
                    , nodes = List.reverse finalB.nodes
                    }
            in
            if not (Check.accept ctx.prog fullGoal cert) then
                Err (Failure ("Internal check failure: Check.accept rejected certificate for " ++ Spec.formulaToString fullGoal))

            else if opts.requireSpec then
                case Check.expandToSpec ctx.prog cert of
                    Nothing ->
                        Err (Failure "Check.expandToSpec returned Nothing")

                    Just specSteps ->
                        case Spec.replaySteps ctx.prog specSteps of
                            Nothing ->
                                Err (Failure "Spec.replaySteps rejected expanded certificate")

                            Just thm ->
                                if List.isEmpty (Spec.assumptionsOf thm) && Spec.conclusionOf thm == fullGoal then
                                    Ok ( cert, True, List.length specSteps )

                                else
                                    Err (Failure "Spec.replaySteps produced mismatched theorem")

            else
                Ok ( cert, False, 0 )


elaborateTopCase :
    ProofCtx
    -> LowerEnv
    -> List String
    -> Formula
    -> Syn.CaseBlock
    -> Builder
    -> Result ProofError ( Int, Builder )
elaborateTopCase ctx env params innerGoal cb b0 =
    let
        ( scrutExpr, _ ) =
            lowerExpr env cb.expression
    in
    case scrutExpr of
        EVar scrutVar ->
            let
                otherParams =
                    List.filter (\p -> p /= scrutVar) params
            in
            if Dict.get scrutVar ctx.paramTypes == Just "Bool" then
                elaborateBoolCase ctx env scrutVar innerGoal cb.cases b0
                    |> Result.andThen (\( idx, b1 ) -> wrapForAlls params idx b1)

            else
                let
                    maybeTypeName =
                        Dict.get scrutVar ctx.paramTypes
                            |> Maybe.andThen (\t -> Maybe.map (\_ -> t) (Dict.get t ctx.prog.types))
                            |> Maybe.withDefault ""
                            |> (\t ->
                                    if String.isEmpty t then
                                        inferTypeFromCaseArms ctx.prog cb.cases

                                    else
                                        Just t
                               )
                in
                case maybeTypeName of
                    Nothing ->
                        Err (Failure ("Cannot determine ADT type for case induction on `" ++ scrutVar ++ "`"))

                    Just typeName ->
                        elaborateAdtCase ctx env typeName scrutVar innerGoal cb.cases b0
                            |> Result.andThen
                                (\( forallScrutIdx, b1 ) ->
                                    -- Reorder quantifiers to match `params` order
                                    reorderForAlls ctx.prog scrutVar otherParams params innerGoal forallScrutIdx b1
                                )

        _ ->
            elaborateInnerCase ctx env innerGoal cb b0
                |> Result.andThen (\( idx, b1 ) -> wrapForAlls params idx b1)


elaborateBoolCase :
    ProofCtx
    -> LowerEnv
    -> String
    -> Formula
    -> Syn.Cases
    -> Builder
    -> Result ProofError ( Int, Builder )
elaborateBoolCase ctx env scrutVar innerGoal cases b0 =
    let
        findArm targetBool =
            List.filterMap
                (\( Node _ pat, rhs ) ->
                    case unwrapPat pat of
                        SynPat.NamedPattern qref [] ->
                            if (targetBool && qref.name == "True") || (not targetBool && qref.name == "False") then
                                Just rhs

                            else
                                Nothing

                        SynPat.AllPattern ->
                            Just rhs

                        _ ->
                            Nothing
                )
                cases
                |> List.head
    in
    case ( findArm True, findArm False ) of
        ( Just trueRhs, Just falseRhs ) ->
            let
                eqT =
                    FEq (EVar scrutVar) (EBool True)

                eqF =
                    FEq (EVar scrutVar) (EBool False)
            in
            emitChecked (NAssume eqT) b0
                |> Result.andThen
                    (\( hT, b1 ) ->
                        let
                            goalT =
                                Spec.substFormula scrutVar (EBool True) innerGoal

                            ctxT =
                                { ctx | hyps = ( eqT, hT ) :: ctx.hyps }
                        in
                        elaborateProofExpr ctxT env goalT (Node.value trueRhs) b1
                            |> Result.andThen (\( gTIdx, b2 ) -> substVarBack scrutVar (EBool True) innerGoal hT gTIdx b2)
                            |> Result.andThen
                                (\( tIdx, b3 ) ->
                                    emitChecked (NAssume eqF) b3
                                        |> Result.andThen
                                            (\( hF, b4 ) ->
                                                let
                                                    goalF =
                                                        Spec.substFormula scrutVar (EBool False) innerGoal

                                                    ctxF =
                                                        { ctx | hyps = ( eqF, hF ) :: ctx.hyps }
                                                in
                                                elaborateProofExpr ctxF env goalF (Node.value falseRhs) b4
                                                    |> Result.andThen (\( gFIdx, b5 ) -> substVarBack scrutVar (EBool False) innerGoal hF gFIdx b5)
                                                    |> Result.andThen (\( fIdx, b6 ) -> emitChecked (NBoolCases (EVar scrutVar) tIdx fIdx) b6)
                                            )
                                )
                    )

        _ ->
            Err (Failure "Bool case in proof must cover both True and False")


substVarBack : String -> Expr -> Formula -> Int -> Int -> Builder -> Result ProofError ( Int, Builder )
substVarBack varName valExpr bodyGoal eqVarValIdx provedSubGoalIdx b0 =
    -- Given eqVarValIdx : EVar varName == valExpr and provedSubGoalIdx : bodyGoal[varName := valExpr],
    -- emit NSym eqVarValIdx : valExpr == EVar varName, then NSubst varName bodyGoal to get bodyGoal!
    if Spec.substFormula varName valExpr bodyGoal == bodyGoal then
        Ok ( provedSubGoalIdx, b0 )

    else
        emitChecked (NSym eqVarValIdx) b0
            |> Result.andThen
                (\( symIdx, b1 ) ->
                    emitChecked (NSubst varName bodyGoal symIdx provedSubGoalIdx) b1
                )


elaborateAdtCase :
    ProofCtx
    -> LowerEnv
    -> String
    -> String
    -> Formula
    -> Syn.Cases
    -> Builder
    -> Result ProofError ( Int, Builder )
elaborateAdtCase ctx env typeName scrutVar innerGoal cases b0 =
    case Dict.get typeName ctx.prog.types of
        Nothing ->
            Err (Failure ("Unknown ADT type for induction: " ++ typeName))

        Just typeDecl ->
            let
                goCtors ctors ctorVarsAcc idxAcc bAcc =
                    case ctors of
                        [] ->
                            emitChecked
                                (NInduct typeName scrutVar innerGoal (List.reverse ctorVarsAcc) (List.reverse idxAcc))
                                bAcc

                        ctor :: rest ->
                            case findCaseArmForCtor ctor cases of
                                Nothing ->
                                    Err (Failure ("Missing case branch for constructor `" ++ ctor.name ++ "`"))

                                Just ( vars, rhsNode ) ->
                                    let
                                        patExpr =
                                            ECtor ctor.name (List.map EVar vars)

                                        branchGoal =
                                            Spec.substFormula scrutVar patExpr innerGoal

                                        recVars =
                                            ctor.recFields
                                                |> List.filterMap (\i -> listAt i vars)

                                        -- Introduce induction hypotheses for recursive fields
                                        ( ihHyps, b1 ) =
                                            List.foldl
                                                (\rv ( hAcc, ba ) ->
                                                    let
                                                        ihF =
                                                            Spec.substFormula scrutVar (EVar rv) innerGoal
                                                    in
                                                    case emitChecked (NAssume ihF) ba of
                                                        Ok ( ihIdx, ba2 ) ->
                                                            ( ( ihF, ihIdx ) :: hAcc, ba2 )

                                                        Err _ ->
                                                            ( hAcc, ba )
                                                )
                                                ( [], bAcc )
                                                recVars

                                        ctxBranch =
                                            { ctx
                                                | hyps = ihHyps ++ ctx.hyps
                                                , ihVar = List.head recVars
                                                , ihFormula = List.head ihHyps |> Maybe.map Tuple.first
                                            }

                                        envBranch =
                                            setLocals (Set.union env.locals (Set.fromList vars)) env
                                    in
                                    elaborateProofExpr ctxBranch envBranch branchGoal (Node.value rhsNode) b1
                                        |> Result.andThen
                                            (\( brIdx, b2 ) ->
                                                goCtors rest (( ctor.name, vars ) :: ctorVarsAcc) (brIdx :: idxAcc) b2
                                            )
            in
            goCtors typeDecl.ctors [] [] b0


findCaseArmForCtor : CtorDecl -> Syn.Cases -> Maybe ( List String, Node Expression )
findCaseArmForCtor ctor cases =
    let
        freshVars n =
            List.range 0 (n - 1) |> List.map (\i -> "$f_" ++ ctor.name ++ "_" ++ String.fromInt i)

        extractPatVar idx pat =
            case unwrapPat pat of
                SynPat.VarPattern v ->
                    v

                _ ->
                    "$f_" ++ ctor.name ++ "_" ++ String.fromInt idx
    in
    case cases of
        [] ->
            Nothing

        ( Node _ rawPat, rhs ) :: rest ->
            case unwrapPat rawPat of
                SynPat.AllPattern ->
                    Just ( freshVars ctor.arity, rhs )

                SynPat.VarPattern _ ->
                    Just ( freshVars ctor.arity, rhs )

                SynPat.ListPattern [] ->
                    if ctor.name == "[]" then
                        Just ( [], rhs )

                    else
                        findCaseArmForCtor ctor rest

                SynPat.UnConsPattern (Node _ h) (Node _ t) ->
                    if ctor.name == "::" then
                        Just ( [ extractPatVar 0 h, extractPatVar 1 t ], rhs )

                    else
                        findCaseArmForCtor ctor rest

                SynPat.TuplePattern ps ->
                    if (ctor.name == "Pair" && List.length ps == 2) || (ctor.name == "Triple" && List.length ps == 3) then
                        Just ( List.indexedMap (\i (Node _ p) -> extractPatVar i p) ps, rhs )

                    else
                        findCaseArmForCtor ctor rest

                SynPat.NamedPattern qref subPats ->
                    if qref.name == ctor.name && List.length subPats == ctor.arity then
                        Just ( List.indexedMap (\i (Node _ p) -> extractPatVar i p) subPats, rhs )

                    else
                        findCaseArmForCtor ctor rest

                _ ->
                    findCaseArmForCtor ctor rest


inferTypeFromCaseArms : Program -> Syn.Cases -> Maybe String
inferTypeFromCaseArms prog cases =
    let
        armCtorName pat =
            case unwrapPat pat of
                SynPat.ListPattern [] ->
                    Just "[]"

                SynPat.UnConsPattern _ _ ->
                    Just "::"

                SynPat.NamedPattern qref _ ->
                    Just qref.name

                SynPat.TuplePattern ps ->
                    if List.length ps == 2 then
                        Just "Pair"

                    else if List.length ps == 3 then
                        Just "Triple"

                    else
                        Nothing

                _ ->
                    Nothing

        ctorNames =
            List.filterMap (\( Node _ p, _ ) -> armCtorName p) cases
    in
    Dict.toList prog.types
        |> List.filterMap
            (\( tName, tDecl ) ->
                let
                    names =
                        List.map .name tDecl.ctors
                in
                if not (List.isEmpty ctorNames) && List.all (\c -> List.member c names) ctorNames then
                    Just tName

                else
                    Nothing
            )
        |> List.head


reorderForAlls :
    Program
    -> String
    -> List String
    -> List String
    -> Formula
    -> Int
    -> Builder
    -> Result ProofError ( Int, Builder )
reorderForAlls _ scrutVar _ fullParams _ forallScrutIdx b0 =
    -- Currently we have `∀scrutVar. innerGoal`. Eliminate `scrutVar` back to `EVar scrutVar`,
    -- then introduce all `fullParams` in exact declaration order!
    emitChecked (NForAllElim (EVar scrutVar) forallScrutIdx) b0
        |> Result.andThen (\( bodyIdx, b1 ) -> wrapForAlls fullParams bodyIdx b1)


wrapForAlls : List String -> Int -> Builder -> Result ProofError ( Int, Builder )
wrapForAlls params idx b0 =
    List.foldr
        (\p res ->
            res |> Result.andThen (\( curIdx, bAcc ) -> emitChecked (NForAllIntro p curIdx) bAcc)
        )
        (Ok ( idx, b0 ))
        params


elaborateProofExpr : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateProofExpr ctx env goal rawExpr b0 =
    let
        expr =
            unwrapExpr rawExpr
    in
    case matchProofCall env "when" expr of
        Just [ condNode, innerNode ] ->
            let
                ( condExpr, _ ) =
                    lowerExpr env condNode

                hypF =
                    FEq condExpr (EBool True)
            in
            case goal of
                FImplies p q ->
                    if p == hypF then
                        emitChecked (NAssume p) b0
                            |> Result.andThen
                                (\( hIdx, b1 ) ->
                                    elaborateProofExpr { ctx | hyps = ( p, hIdx ) :: ctx.hyps } env q (Node.value innerNode) b1
                                        |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                                )

                    else
                        Err (Failure "when condition does not match implication hypothesis")

                _ ->
                    Err (Failure "when used on non-implication goal")

        _ ->
            case matchProofCall env "assume" expr of
                Just [ _, innerNode ] ->
                    case goal of
                        FImplies p q ->
                            emitChecked (NAssume p) b0
                                |> Result.andThen
                                    (\( hIdx, b1 ) ->
                                        elaborateProofExpr { ctx | hyps = ( p, hIdx ) :: ctx.hyps } env q (Node.value innerNode) b1
                                            |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                                    )

                        _ ->
                            Err (Failure "assume used on non-implication goal")

                _ ->
                    case matchProofCall env "claim" expr of
                        Just [ _, stepsNode ] ->
                            elaborateSteps ctx env goal (Node.value stepsNode) b0

                        _ ->
                            case matchProofCall env "trivial" expr of
                                Just [] ->
                                    proveFormulaAuto 2 ctx goal b0

                                _ ->
                                    case expr of
                                        CaseExpression cb ->
                                            elaborateInnerCase ctx env goal cb b0

                                        _ ->
                                            Err (Failure "Unsupported proof expression (expected claim, when, assume, trivial, or case)")


elaborateInnerCase : ProofCtx -> LowerEnv -> Formula -> Syn.CaseBlock -> Builder -> Result ProofError ( Int, Builder )
elaborateInnerCase ctx env goal cb b0 =
    let
        ( scrutExpr, _ ) =
            lowerExpr env cb.expression
    in
    case scrutExpr of
        EVar scrutVar ->
            if Dict.get scrutVar ctx.paramTypes == Just "Bool" then
                elaborateBoolCase ctx env scrutVar goal cb.cases b0

            else
                case
                    Dict.get scrutVar ctx.paramTypes
                        |> Maybe.andThen (\t -> Maybe.map (\_ -> t) (Dict.get t ctx.prog.types))
                        |> (\m ->
                                case m of
                                    Just t ->
                                        Just t

                                    Nothing ->
                                        inferTypeFromCaseArms ctx.prog cb.cases
                           )
                of
                    Just typeName ->
                        elaborateAdtCase ctx env typeName scrutVar goal cb.cases b0
                            |> Result.andThen (\( fIdx, b1 ) -> emitChecked (NForAllElim (EVar scrutVar) fIdx) b1)

                    Nothing ->
                        Err (Failure ("Cannot infer ADT type for inner case on `" ++ scrutVar ++ "`"))

        _ ->
            -- Case split on a general total expression (e.g., `Elm.stepTotal prog expr` or `Check.replayReduce fuel prog next`)!
            case inferTypeFromCaseArms ctx.prog cb.cases of
                Nothing ->
                    Err (Failure ("Cannot infer ADT type for inner case on `" ++ Elm.exprToString scrutExpr ++ "`"))

                Just "Bool" ->
                    let
                        hT =
                            FEq scrutExpr (EBool True)

                        hF =
                            FEq scrutExpr (EBool False)
                    in
                    case ( findBoolCaseArm True cb.cases, findBoolCaseArm False cb.cases ) of
                        ( Just tNode, Just fNode ) ->
                            emitChecked (NAssume hT) b0
                                |> Result.andThen
                                    (\( htIdx, b1 ) ->
                                        elaborateProofExpr { ctx | hyps = ( hT, htIdx ) :: ctx.hyps } env goal (Node.value tNode) b1
                                            |> Result.andThen
                                                (\( tIdx, b2 ) ->
                                                    emitChecked (NAssume hF) b2
                                                        |> Result.andThen
                                                            (\( hfIdx, b3 ) ->
                                                                elaborateProofExpr { ctx | hyps = ( hF, hfIdx ) :: ctx.hyps } env goal (Node.value fNode) b3
                                                                    |> Result.andThen (\( fIdx, b4 ) -> emitChecked (NBoolCases scrutExpr tIdx fIdx) b4)
                                                            )
                                                )
                                    )

                        _ ->
                            Err (Failure "Bool case expression must cover both True and False")

                Just typeName ->
                    -- Prove `∀$sc. (scrutExpr == $sc) => goal` by `NInduct typeName "$sc"`, then instantiate at `scrutExpr` + `NRefl scrutExpr`!
                    let
                        scVar =
                            freshIdent (Set.union (Elm.freeVars scrutExpr) (Spec.formulaFreeVars goal)) "$sc"

                        eqHyp =
                            FEq scrutExpr (EVar scVar)

                        inductBody =
                            FImplies eqHyp goal
                    in
                    case Dict.get typeName ctx.prog.types of
                        Nothing ->
                            Err (Failure ("Unknown ADT type: " ++ typeName))

                        Just typeDecl ->
                            let
                                goCtors ctors cvAcc idxAcc bAcc =
                                    case ctors of
                                        [] ->
                                            emitChecked
                                                (NInduct typeName scVar inductBody (List.reverse cvAcc) (List.reverse idxAcc))
                                                bAcc
                                                |> Result.andThen (\( faIdx, b1 ) -> emitChecked (NForAllElim scrutExpr faIdx) b1)
                                                |> Result.andThen
                                                    (\( impIdx, b2 ) ->
                                                        emitChecked (NRefl scrutExpr) b2
                                                            |> Result.andThen (\( rIdx, b3 ) -> emitChecked (NModusPonens impIdx rIdx) b3)
                                                    )

                                        ctor :: rest ->
                                            case findCaseArmForCtor ctor cb.cases of
                                                Nothing ->
                                                    Err (Failure ("Missing case branch for constructor `" ++ ctor.name ++ "`"))

                                                Just ( vars, rhsNode ) ->
                                                    let
                                                        patExpr =
                                                            ECtor ctor.name (List.map EVar vars)

                                                        brHyp =
                                                            FEq scrutExpr patExpr

                                                        envBr =
                                                            setLocals (Set.union env.locals (Set.fromList vars)) env
                                                    in
                                                    emitChecked (NAssume brHyp) bAcc
                                                        |> Result.andThen
                                                            (\( hIdx, b1 ) ->
                                                                elaborateProofExpr { ctx | hyps = ( brHyp, hIdx ) :: ctx.hyps } envBr goal (Node.value rhsNode) b1
                                                                    |> Result.andThen (\( gIdx, b2 ) -> emitChecked (NDischarge brHyp gIdx) b2)
                                                                    |> Result.andThen (\( impIdx, b3 ) -> goCtors rest (( ctor.name, vars ) :: cvAcc) (impIdx :: idxAcc) b3)
                                                            )
                            in
                            goCtors typeDecl.ctors [] [] b0


findBoolCaseArm : Bool -> Syn.Cases -> Maybe (Node Expression)
findBoolCaseArm target cases =
    List.filterMap
        (\( Node _ pat, rhs ) ->
            case unwrapPat pat of
                SynPat.NamedPattern qref [] ->
                    if (target && qref.name == "True") || (not target && qref.name == "False") then
                        Just rhs

                    else
                        Nothing

                SynPat.AllPattern ->
                    Just rhs

                _ ->
                    Nothing
        )
        cases
        |> List.head



-- TACTIC / STEPS ELABORATION


elaborateSteps : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateSteps ctx env goal rawSteps b0 =
    let
        steps =
            unwrapExpr rawSteps
    in
    case matchProofCall env "todo" steps of
        Just [] ->
            Err (HoleError goal (List.map Tuple.first ctx.hyps))

        _ ->
            case matchProofCall env "refl" steps of
                Just [] ->
                    proveByCompute 300 ctx goal b0

                _ ->
                    case matchProofCall env "compute" steps of
                        Just [ fuelNode ] ->
                            let
                                ( fuelExpr, _ ) =
                                    lowerExpr env fuelNode

                                fuel =
                                    case fuelExpr of
                                        EInt n ->
                                            n

                                        _ ->
                                            300
                            in
                            proveByCompute fuel ctx goal b0

                        _ ->
                            case matchProofCall env "rewrite" steps of
                                Just [ proofRefNode, restNode ] ->
                                    elaborateRewrite False ctx env goal proofRefNode restNode b0

                                _ ->
                                    case matchProofCall env "rewriteRev" steps of
                                        Just [ proofRefNode, restNode ] ->
                                            elaborateRewrite True ctx env goal proofRefNode restNode b0

                                        _ ->
                                            case matchProofCall env "use" steps of
                                                Just [ proofRefNode ] ->
                                                    elaborateUse ctx env goal proofRefNode b0

                                                _ ->
                                                    case matchProofCall env "split" steps of
                                                        Just [ lNode, rNode ] ->
                                                            case goal of
                                                                FAnd p q ->
                                                                    elaborateSteps ctx env p (Node.value lNode) b0
                                                                        |> Result.andThen
                                                                            (\( pIdx, b1 ) ->
                                                                                elaborateSteps ctx env q (Node.value rNode) b1
                                                                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NAndIntro pIdx qIdx) b2)
                                                                            )

                                                                _ ->
                                                                    Err (Failure "split requires a conjunction (`and`) goal")

                                                        _ ->
                                                            case matchProofCall env "left" steps of
                                                                Just [ sNode ] ->
                                                                    case goal of
                                                                        FOr p q ->
                                                                            elaborateSteps ctx env p (Node.value sNode) b0
                                                                                |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NOrLeft q pIdx) b1)

                                                                        _ ->
                                                                            Err (Failure "left requires a disjunction (`or`) goal")

                                                                _ ->
                                                                    case matchProofCall env "right" steps of
                                                                        Just [ sNode ] ->
                                                                            case goal of
                                                                                FOr p q ->
                                                                                    elaborateSteps ctx env q (Node.value sNode) b0
                                                                                        |> Result.andThen (\( qIdx, b1 ) -> emitChecked (NOrRight p qIdx) b1)

                                                                                _ ->
                                                                                    Err (Failure "right requires a disjunction (`or`) goal")

                                                                        _ ->
                                                                            case matchProofCall env "impossible" steps of
                                                                                Just [] ->
                                                                                    emitContradiction ctx goal b0

                                                                                _ ->
                                                                                    case matchProofCall env "discriminate" steps of
                                                                                        Just [ proofRefNode ] ->
                                                                                            resolveProofRef ctx env proofRefNode b0
                                                                                                |> Result.andThen
                                                                                                    (\( eqIdx, b1 ) ->
                                                                                                        emitChecked (NCtorDisj eqIdx) b1
                                                                                                            |> Result.andThen (\( fIdx, b2 ) -> emitChecked (NExFalso goal fIdx) b2)
                                                                                                    )

                                                                                        _ ->
                                                                                            case matchProofCall env "inject" steps of
                                                                                                Just [ idxNode, proofRefNode, restNode ] ->
                                                                                                    let
                                                                                                        fieldIdx =
                                                                                                            case Tuple.first (lowerExpr env idxNode) of
                                                                                                                EInt n ->
                                                                                                                    n

                                                                                                                _ ->
                                                                                                                    0
                                                                                                    in
                                                                                                    resolveProofRef ctx env proofRefNode b0
                                                                                                        |> Result.andThen
                                                                                                            (\( eqIdx, b1 ) ->
                                                                                                                emitChecked (NCtorInj fieldIdx eqIdx) b1
                                                                                                                    |> Result.andThen
                                                                                                                        (\( injIdx, b2 ) ->
                                                                                                                            let
                                                                                                                                injF =
                                                                                                                                    Array.get injIdx b2.facts
                                                                                                                                        |> Maybe.map .conclusion
                                                                                                                                        |> Maybe.withDefault FTrue
                                                                                                                            in
                                                                                                                            elaborateSteps { ctx | hyps = ( injF, injIdx ) :: ctx.hyps } env goal (Node.value restNode) b2
                                                                                                                        )
                                                                                                            )

                                                                                                _ ->
                                                                                                    case matchProofCall env "byCases" steps of
                                                                                                        Just [ condNode, tNode, fNode ] ->
                                                                                                            let
                                                                                                                ( condExpr, _ ) =
                                                                                                                    lowerExpr env condNode
                                                                                                            in
                                                                                                            elaborateByCases ctx env goal condExpr (Node.value tNode) (Node.value fNode) b0

                                                                                                        _ ->
                                                                                                            case matchProofCall env "induct" steps of
                                                                                                                Just [ varNode ] ->
                                                                                                                    case Tuple.first (lowerExpr env varNode) of
                                                                                                                        EVar vName ->
                                                                                                                            proveByStructuralInduct 2 ctx vName goal b0

                                                                                                                        _ ->
                                                                                                                            Err (Failure "induct expects a variable parameter")

                                                                                                                _ ->
                                                                                                                    case matchProofCall env "natInduct" steps of
                                                                                                                        Just [ varNode, baseNode, stepNode ] ->
                                                                                                                            case Tuple.first (lowerExpr env varNode) of
                                                                                                                                EVar vName ->
                                                                                                                                    elaborateNatInduct ctx env goal vName (Node.value baseNode) (Node.value stepNode) b0

                                                                                                                                _ ->
                                                                                                                                    Err (Failure "natInduct expects an Int variable")

                                                                                                                        _ ->
                                                                                                                            case matchProofCall env "omega" steps of
                                                                                                                                Just [] ->
                                                                                                                                    emitOmega ctx goal b0

                                                                                                                                _ ->
                                                                                                                                    case matchProofCall env "simp" steps of
                                                                                                                                        Just [ listNode ] ->
                                                                                                                                            elaborateSimp ctx env goal (Node.value listNode) b0

                                                                                                                                        _ ->
                                                                                                                                            case matchProofCall env "auto" steps of
                                                                                                                                                Just [] ->
                                                                                                                                                    proveFormulaAuto 5 ctx goal b0

                                                                                                                                                _ ->
                                                                                                                                                    Err (Failure "Unrecognized Proof.Steps tactic")


elaborateByCases : ProofCtx -> LowerEnv -> Formula -> Expr -> Expression -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateByCases ctx env goal condExpr trueSteps falseSteps b0 =
    let
        hTFormula =
            FEq condExpr (EBool True)

        hFFormula =
            FEq condExpr (EBool False)
    in
    emitChecked (NAssume hTFormula) b0
        |> Result.andThen
            (\( hT, b1 ) ->
                elaborateSteps { ctx | hyps = ( hTFormula, hT ) :: ctx.hyps } env goal trueSteps b1
                    |> Result.andThen
                        (\( tIdx, b2 ) ->
                            emitChecked (NAssume hFFormula) b2
                                |> Result.andThen
                                    (\( hF, b3 ) ->
                                        elaborateSteps { ctx | hyps = ( hFFormula, hF ) :: ctx.hyps } env goal falseSteps b3
                                            |> Result.andThen (\( fIdx, b4 ) -> emitChecked (NBoolCases condExpr tIdx fIdx) b4)
                                    )
                        )
            )


elaborateNatInduct : ProofCtx -> LowerEnv -> Formula -> String -> Expression -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateNatInduct ctx env goal varName baseSteps stepSteps b0 =
    -- Goal may be `0 <= n == True => P(n)` OR `P(n)` under assumption `0 <= n == True` in ctx.hyps
    let
        nonNegHyp =
            FEq (EPrim PLe [ EInt 0, EVar varName ]) (EBool True)

        ( bodyGoal, wrapImplies ) =
            case goal of
                FImplies p q ->
                    if p == nonNegHyp then
                        ( q, True )

                    else
                        ( goal, False )

                _ ->
                    ( goal, False )

        baseGoal =
            Spec.substFormula varName (EInt 0) bodyGoal

        stepGoal =
            Spec.substFormula varName (EPrim PAdd [ EVar varName, EInt 1 ]) bodyGoal
    in
    elaborateSteps ctx env baseGoal baseSteps b0
        |> Result.andThen
            (\( baseIdx, b1 ) ->
                emitChecked (NAssume nonNegHyp) b1
                    |> Result.andThen
                        (\( hNN, b2 ) ->
                            emitChecked (NAssume bodyGoal) b2
                                |> Result.andThen
                                    (\( hIH, b3 ) ->
                                        let
                                            ctxStep =
                                                { ctx | hyps = ( bodyGoal, hIH ) :: ( nonNegHyp, hNN ) :: ctx.hyps }
                                        in
                                        elaborateSteps ctxStep env stepGoal stepSteps b3
                                            |> Result.andThen
                                                (\( stepIdx, b4 ) ->
                                                    emitChecked (NNatInduct varName bodyGoal baseIdx stepIdx) b4
                                                        |> Result.andThen
                                                            (\( natIdx, b5 ) ->
                                                                emitChecked (NForAllElim (EVar varName) natIdx) b5
                                                                    |> Result.andThen
                                                                        (\( impIdx, b6 ) ->
                                                                            if wrapImplies then
                                                                                Ok ( impIdx, b6 )

                                                                            else
                                                                                case findHyp nonNegHyp ctx.hyps of
                                                                                    Just nnIdx ->
                                                                                        emitChecked (NModusPonens impIdx nnIdx) b6

                                                                                    Nothing ->
                                                                                        emitOmega ctx nonNegHyp b6
                                                                                            |> Result.andThen (\( nnIdx, b7 ) -> emitChecked (NModusPonens impIdx nnIdx) b7)
                                                                        )
                                                            )
                                                )
                                    )
                        )
            )


elaborateRewrite : Bool -> ProofCtx -> LowerEnv -> Formula -> Node Expression -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateRewrite reverse ctx env goal proofRefNode restNode b0 =
    resolveProofRef ctx env proofRefNode b0
        |> Result.andThen
            (\( rawEqIdx, b1 ) ->
                let
                    maybeFlip =
                        if reverse then
                            emitChecked (NSym rawEqIdx) b1

                        else
                            Ok ( rawEqIdx, b1 )
                in
                maybeFlip
                    |> Result.andThen
                        (\( eqIdx, b2 ) ->
                            case Array.get eqIdx b2.facts |> Maybe.map .conclusion of
                                Just (FEq lhs rhs) ->
                                    rewriteGoalWithEq eqIdx lhs rhs goal (\g2 bNext -> elaborateSteps ctx env g2 (Node.value restNode) bNext) b2

                                Just other ->
                                    Err (Failure ("rewrite expects an equality proof, got: " ++ Spec.formulaToString other))

                                Nothing ->
                                    Err (Failure "Invalid rewrite fact index")
                        )
            )


rewriteGoalWithEq :
    Int
    -> Expr
    -> Expr
    -> Formula
    -> (Formula -> Builder -> Result ProofError ( Int, Builder ))
    -> Builder
    -> Result ProofError ( Int, Builder )
rewriteGoalWithEq eqIdx eqL eqR goal proveRest b0 =
    -- Strategy:
    -- 1. If `eqL` occurs directly in `goal`, build template replacing `eqL` with `$rw`,
    --    prove `goal' = goal[eqL := eqR]`, then apply `NSubst "$rw" tmpl (NSym eqIdx) proofOfGoal'`.
    -- 2. If `goal` is `FEq a b` and `eqL` does not occur syntactically in `a` or `b`,
    --    step `a` and `b` via `Check.reduce` (a few steps, stopping as soon as `eqL` appears!),
    --    bridge via `NCompute`, rewrite the reduced term, prove the rest, and `NTrans`!
    let
        rwVar =
            "$rw"

        directTmpl =
            replaceExprInFormula eqL (EVar rwVar) goal
    in
    if Spec.substFormula rwVar eqL directTmpl == goal && Set.member rwVar (Spec.formulaFreeVars directTmpl) then
        let
            rewrittenGoal =
                Spec.substFormula rwVar eqR directTmpl
        in
        proveRest rewrittenGoal b0
            |> Result.andThen
                (\( restIdx, b1 ) ->
                    emitChecked (NSym eqIdx) b1
                        |> Result.andThen
                            (\( symIdx, b2 ) ->
                                emitChecked (NSubst rwVar directTmpl symIdx restIdx) b2
                            )
                )

    else
        case goal of
            FEq a b ->
                let
                    ( rawFuelA, rawARed ) =
                        reduceUntilContains b0.prog 200 eqL a

                    ( rawFuelB, rawBRed ) =
                        reduceUntilContains b0.prog 200 eqL b

                    ( fuelA, aRed ) =
                        if containsExpr eqL rawARed then
                            ( rawFuelA, rawARed )

                        else
                            ( 0, a )

                    ( fuelB, bRed ) =
                        if containsExpr eqL rawBRed then
                            ( rawFuelB, rawBRed )

                        else
                            ( 0, b )

                    redGoal =
                        FEq aRed bRed

                    tmpl =
                        replaceExprInFormula eqL (EVar rwVar) redGoal
                in
                if Set.member rwVar (Spec.formulaFreeVars tmpl) then
                    let
                        rewrittenGoal =
                            Spec.substFormula rwVar eqR tmpl
                    in
                    emitChecked (NCompute fuelA 0 a aRed) b0
                        |> Result.andThen
                            (\( aEqIdx, b1 ) ->
                                emitChecked (NCompute 0 fuelB bRed b) b1
                                    |> Result.andThen
                                        (\( bEqIdx, b2 ) ->
                                            proveRest rewrittenGoal b2
                                                |> Result.andThen
                                                    (\( restIdx, b3 ) ->
                                                        emitChecked (NSym eqIdx) b3
                                                            |> Result.andThen
                                                                (\( symIdx, b4 ) ->
                                                                    emitChecked (NSubst rwVar tmpl symIdx restIdx) b4
                                                                        |> Result.andThen
                                                                            (\( midIdx, b5 ) ->
                                                                                emitChecked (NTrans aEqIdx midIdx) b5
                                                                                    |> Result.andThen (\( abIdx, b6 ) -> emitChecked (NTrans abIdx bEqIdx) b6)
                                                                            )
                                                                )
                                                    )
                                        )
                            )

                else
                    -- Also try simplifying self-eqs (`x == x` -> `True`) and `(x + k) - k` -> `x` to expose `eqL`,
                    -- stopping as soon as `eqL` appears so we never unfold past `eqL`!
                    emitSimplifySelfEqsStop (Just eqL) 500 a b0
                        |> Result.andThen
                            (\( eqASimp, aSimp, b1 ) ->
                                emitSimplifySelfEqsStop (Just eqL) 500 b b1
                                    |> Result.andThen
                                        (\( eqBSimp, bSimp, b2 ) ->
                                            let
                                                simpGoal =
                                                    FEq aSimp bSimp

                                                tmplSimp =
                                                    replaceExprInFormula eqL (EVar rwVar) simpGoal
                                            in
                                            if Set.member rwVar (Spec.formulaFreeVars tmplSimp) then
                                                let
                                                    rewrittenSimp =
                                                        Spec.substFormula rwVar eqR tmplSimp
                                                in
                                                proveRest rewrittenSimp b2
                                                    |> Result.andThen
                                                        (\( restIdx, b3 ) ->
                                                            emitChecked (NSym eqIdx) b3
                                                                |> Result.andThen (\( symIdx, b4 ) -> emitChecked (NSubst rwVar tmplSimp symIdx restIdx) b4)
                                                                |> Result.andThen (\( midIdx, b5 ) -> emitChecked (NTrans eqASimp midIdx) b5)
                                                                |> Result.andThen
                                                                    (\( abIdx, b6 ) ->
                                                                        emitChecked (NSym eqBSimp) b6
                                                                            |> Result.andThen (\( symB, b7 ) -> emitChecked (NTrans abIdx symB) b7)
                                                                    )
                                                        )

                                            else
                                                proveRest goal b0
                                        )
                            )

            _ ->
                proveRest goal b0


reduceUntilContains : Program -> Int -> Expr -> Expr -> ( Int, Expr )
reduceUntilContains prog maxFuel needle start =
    let
        go used cur =
            if containsExpr needle cur || used >= maxFuel then
                ( used, cur )

            else
                case Elm.stepTotal prog cur of
                    Nothing ->
                        ( used, cur )

                    Just next ->
                        go (used + 1) next
    in
    go 0 start


elaborateUse : ProofCtx -> LowerEnv -> Formula -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateUse ctx env goal proofRefNode b0 =
    resolveProofRef ctx env proofRefNode b0
        |> Result.andThen
            (\( refIdx, b1 ) ->
                case Array.get refIdx b1.facts |> Maybe.map .conclusion of
                    Just concl ->
                        if concl == goal then
                            Ok ( refIdx, b1 )

                        else
                            -- Try computing equivalence or Modus Ponens on implication
                            bridgeFactToGoal ctx refIdx concl goal b1

                    Nothing ->
                        Err (Failure "Invalid lemma reference")
            )


elaborateSimp : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateSimp ctx env goal listExpr b0 =
    let
        lemmaNodes =
            case unwrapExpr listExpr of
                ListExpr items ->
                    items

                _ ->
                    []

        applyNext remaining curGoal bAcc =
            case remaining of
                [] ->
                    proveFormulaAuto 1 ctx curGoal bAcc

                n :: rest ->
                    case resolveProofRef ctx env n bAcc of
                        Ok ( eqIdx, b1 ) ->
                            case Array.get eqIdx b1.facts |> Maybe.map .conclusion of
                                Just (FEq eqL eqR) ->
                                    rewriteGoalWithEq eqIdx eqL eqR curGoal (\g2 bNext -> applyNext rest g2 bNext) b1

                                _ ->
                                    applyNext rest curGoal b1

                        Err _ ->
                            applyNext rest curGoal bAcc
    in
    applyNext lemmaNodes goal b0


resolveProofRef : ProofCtx -> LowerEnv -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
resolveProofRef ctx env refNode b0 =
    let
        ( rawExpr, _ ) =
            lowerExpr env refNode

        ( headExpr, args ) =
            unrollApp rawExpr
    in
    case headExpr of
        EVar refName ->
            -- 1. Check if this is a recursive call to the current theorem (Induction Hypothesis!)
            let
                shortRef =
                    shortName refName
            in
            if shortRef == ctx.selfName then
                -- Match against local IH hypotheses ONLY (strict subterm enforced by NInduct/NNatInduct!)
                matchInductionHyp ctx args b0

            else
                -- 2. Check verified earlier lemmas (splicing their verified DAG certificate!)
                case Dict.get refName ctx.lemmas |> Maybe.map Just |> Maybe.withDefault (Dict.get shortRef ctx.lemmas) of
                    Just lemma ->
                        spliceLemma lemma b0
                            |> Result.andThen (\pair -> instantiateWithArgs ctx args pair)

                    Nothing ->
                        Err (Failure ("Unknown or unverified proof/lemma reference `" ++ refName ++ "` (circular or out-of-order references are forbidden)"))

        _ ->
            Err (Failure "Proof reference must name a verified lemma or induction hypothesis")


matchInductionHyp : ProofCtx -> List Expr -> Builder -> Result ProofError ( Int, Builder )
matchInductionHyp ctx args b0 =
    let
        -- Look for any hypothesis in ctx.hyps matching substituting `selfParams` with `args`
        matching =
            List.filter
                (\( hypF, _ ) ->
                    case ctx.ihFormula of
                        Just ihF ->
                            hypF == ihF

                        Nothing ->
                            True
                )
                ctx.hyps
    in
    case matching of
        ( _, idx ) :: _ ->
            -- Verify that at least one arg matches the exact subterm variable `ihVar` if set
            case ctx.ihVar of
                Just subVar ->
                    if List.member (EVar subVar) args then
                        Ok ( idx, b0 )

                    else
                        Err (Failure ("Recursive proof call must pass the strict structural subterm `" ++ subVar ++ "` (found " ++ String.join ", " (List.map Elm.exprToString args) ++ ")"))

                Nothing ->
                    Err (Failure "Recursive proof call is only allowed inside structural or nat induction")

        [] ->
            Err (Failure "No induction hypothesis available for recursive proof call")


spliceLemma : VerifiedLemma -> Builder -> Result ProofError ( Int, Builder )
spliceLemma lemma b0 =
    case Dict.get lemma.name b0.lemmaCache of
        Just cachedIdx ->
            Ok ( cachedIdx, b0 )

        Nothing ->
            let
                offset =
                    Array.length b0.facts

                shiftedNodes =
                    List.map (shiftCertNode offset) lemma.certificate.nodes

                go nodes bAcc lastIdx =
                    case nodes of
                        [] ->
                            case lastIdx of
                                Just idx ->
                                    Ok ( idx, { bAcc | lemmaCache = Dict.insert lemma.name idx bAcc.lemmaCache } )

                                Nothing ->
                                    Err (Failure ("Empty lemma certificate: " ++ lemma.name))

                        n :: rest ->
                            emitChecked n bAcc
                                |> Result.andThen (\( idx, bNext ) -> go rest bNext (Just idx))
            in
            go shiftedNodes b0 Nothing


shiftCertNode : Int -> CertNode -> CertNode
shiftCertNode off node =
    let
        s i =
            i + off
    in
    case node of
        NTrueIntro ->
            NTrueIntro

        NAssume p ->
            NAssume p

        NDischarge p i ->
            NDischarge p (s i)

        NModusPonens i j ->
            NModusPonens (s i) (s j)

        NAndIntro i j ->
            NAndIntro (s i) (s j)

        NAndLeft i ->
            NAndLeft (s i)

        NAndRight i ->
            NAndRight (s i)

        NOrLeft q i ->
            NOrLeft q (s i)

        NOrRight p i ->
            NOrRight p (s i)

        NOrElim i j k ->
            NOrElim (s i) (s j) (s k)

        NNotIntro p i ->
            NNotIntro p (s i)

        NNotElim i j ->
            NNotElim (s i) (s j)

        NExFalso q i ->
            NExFalso q (s i)

        NRefl e ->
            NRefl e

        NSym i ->
            NSym (s i)

        NTrans i j ->
            NTrans (s i) (s j)

        NCompute fl fr l r ->
            NCompute fl fr l r

        NStepTotal e ->
            NStepTotal e

        NStepRaw e ->
            NStepRaw e

        NEvalRefl e ->
            NEvalRefl e

        NEvalTrans i j ->
            NEvalTrans (s i) (s j)

        NSubst v t i j ->
            NSubst v t (s i) (s j)

        NCtorDisj i ->
            NCtorDisj (s i)

        NCtorInj f i ->
            NCtorInj f (s i)

        NForAllIntro x i ->
            NForAllIntro x (s i)

        NForAllElim e i ->
            NForAllElim e (s i)

        NExistsIntro e x b i ->
            NExistsIntro e x b (s i)

        NInduct tn vn b cv idxs ->
            NInduct tn vn b cv (List.map s idxs)

        NNatInduct vn b i j ->
            NNatInduct vn b (s i) (s j)

        NBoolCases e i j ->
            NBoolCases e (s i) (s j)

        NIntAxiom ax ->
            NIntAxiom ax


instantiateWithArgs : ProofCtx -> List Expr -> ( Int, Builder ) -> Result ProofError ( Int, Builder )
instantiateWithArgs ctx args ( startIdx, b0 ) =
    let
        applyArgs remaining idx bAcc =
            case remaining of
                [] ->
                    dischargeImplications ctx idx bAcc

                arg :: rest ->
                    if Elm.isValue ctx.prog arg then
                        emitChecked (NForAllElim arg idx) bAcc
                            |> Result.andThen (\( nextIdx, b2 ) -> applyArgs rest nextIdx b2)

                    else
                        -- Compute arg to a value first, instantiate with value, then rewrite back!
                        let
                            ( fuel, val ) =
                                reduceToValue ctx.prog 200 arg
                        in
                        if Elm.isValue ctx.prog val then
                            emitChecked (NForAllElim val idx) bAcc
                                |> Result.andThen
                                    (\( nextIdx, b2 ) ->
                                        emitChecked (NCompute 0 fuel val arg) b2
                                            |> Result.andThen
                                                (\( eqIdx, b3 ) ->
                                                    case Array.get nextIdx b3.facts |> Maybe.map .conclusion of
                                                        Just concl ->
                                                            let
                                                                tmpl =
                                                                    replaceExprInFormula val (EVar "$arg") concl
                                                            in
                                                            if Set.member "$arg" (Spec.formulaFreeVars tmpl) then
                                                                emitChecked (NSubst "$arg" tmpl eqIdx nextIdx) b3
                                                                    |> Result.andThen (\( rwIdx, b4 ) -> applyArgs rest rwIdx b4)

                                                            else
                                                                applyArgs rest nextIdx b3

                                                        Nothing ->
                                                            applyArgs rest nextIdx b3
                                                )
                                    )

                        else
                            Err (Failure ("Cannot instantiate universal quantifier with non-value expression: " ++ Elm.exprToString arg))
    in
    applyArgs args startIdx b0


dischargeImplications : ProofCtx -> Int -> Builder -> Result ProofError ( Int, Builder )
dischargeImplications ctx idx b0 =
    case Array.get idx b0.facts |> Maybe.map .conclusion of
        Just (FImplies p _) ->
            case findHyp p ctx.hyps of
                Just pIdx ->
                    emitChecked (NModusPonens idx pIdx) b0
                        |> Result.andThen (\( nextIdx, b1 ) -> dischargeImplications ctx nextIdx b1)

                Nothing ->
                    case proveFormulaAuto 1 ctx p b0 of
                        Ok ( pIdx, b1 ) ->
                            emitChecked (NModusPonens idx pIdx) b1
                                |> Result.andThen (\( nextIdx, b2 ) -> dischargeImplications ctx nextIdx b2)

                        Err _ ->
                            Ok ( idx, b0 )

        _ ->
            Ok ( idx, b0 )


bridgeFactToGoal : ProofCtx -> Int -> Formula -> Formula -> Builder -> Result ProofError ( Int, Builder )
bridgeFactToGoal ctx factIdx factConcl goal b0 =
    case ( factConcl, goal ) of
        ( FImplies p q, _ ) ->
            if q == goal then
                proveFormulaAuto 2 ctx p b0
                    |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NModusPonens factIdx pIdx) b1)

            else
                proveFormulaAuto 2 ctx p b0
                    |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NModusPonens factIdx pIdx) b1)
                    |> Result.andThen (\( qIdx, b2 ) -> bridgeFactToGoal ctx qIdx q goal b2)

        ( FForAll y yBody, FForAll x xBody ) ->
            -- Alpha-convert / discharge inner implications under universal quantifier!
            emitChecked (NForAllElim (EVar x) factIdx) b0
                |> Result.andThen
                    (\( instIdx, b1 ) ->
                        let
                            instConcl =
                                Spec.substFormula y (EVar x) yBody
                        in
                        if instConcl == xBody then
                            emitChecked (NForAllIntro x instIdx) b1

                        else
                            bridgeFactToGoal ctx instIdx instConcl xBody b1
                                |> Result.andThen (\( bodyIdx, b2 ) -> emitChecked (NForAllIntro x bodyIdx) b2)
                    )

        ( FEq a b, FEq c d ) ->
            -- Try bridging c == a via Compute, then a == b, then b == d via Compute
            emitComputeEq 200 c a b0
                |> Result.andThen
                    (\( caIdx, b1 ) ->
                        emitComputeEq 200 b d b1
                            |> Result.andThen
                                (\( bdIdx, b2 ) ->
                                    emitChecked (NTrans caIdx factIdx) b2
                                        |> Result.andThen (\( cbIdx, b3 ) -> emitChecked (NTrans cbIdx bdIdx) b3)
                                )
                    )

        _ ->
            Err (Failure ("Lemma conclusion `" ++ Spec.formulaToString factConcl ++ "` does not match goal `" ++ Spec.formulaToString goal ++ "`"))



-- AUTOMATED PROOF SEARCH (`auto`) -> ALWAYS EMITS CHECKED CERTIFICATES


proveFormulaAuto : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveFormulaAuto depth ctx goal b0 =
    case findHyp goal ctx.hyps of
        Just idx ->
            Ok ( idx, b0 )

        Nothing ->
            case goal of
                FTrue ->
                    emitChecked NTrueIntro b0

                FImplies p q ->
                    emitChecked (NAssume p) b0
                        |> Result.andThen
                            (\( hIdx, b1 ) ->
                                proveFormulaAuto depth { ctx | hyps = ( p, hIdx ) :: ctx.hyps } q b1
                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                            )

                FForAll x body ->
                    -- Check if an alpha-equivalent `FForAll y yBody` is already in `ctx.hyps`!
                    case
                        firstJust
                            (\( hf, hIdx ) ->
                                case hf of
                                    FForAll y yBody ->
                                        if Spec.substFormula y (EVar x) yBody == body then
                                            Just hIdx

                                        else
                                            Nothing

                                    _ ->
                                        Nothing
                            )
                            ctx.hyps
                    of
                        Just hIdx ->
                            emitChecked (NForAllElim (EVar x) hIdx) b0
                                |> Result.andThen (\( eIdx, b1 ) -> emitChecked (NForAllIntro x eIdx) b1)

                        Nothing ->
                            proveFormulaAuto depth ctx body b0
                                |> Result.andThen (\( bIdx, b1 ) -> emitChecked (NForAllIntro x bIdx) b1)

                FExists x body ->
                    -- Try witness candidates (0, True, False, [], or matching equality hyp)
                    let
                        witnesses =
                            [ EInt 0, EInt 1, EBool True, EBool False, ECtor "[]" [], EUnit ]
                                ++ List.filterMap
                                    (\( f, _ ) ->
                                        case f of
                                            FEq _ rhs ->
                                                if Elm.isValue ctx.prog rhs then
                                                    Just rhs

                                                else
                                                    Nothing

                                            _ ->
                                                Nothing
                                    )
                                    ctx.hyps
                    in
                    tryFirstCandidate
                        (\w ->
                            proveFormulaAuto depth ctx (Spec.substFormula x w body) b0
                                |> Result.andThen (\( wIdx, b1 ) -> emitChecked (NExistsIntro w x body wIdx) b1)
                        )
                        witnesses
                        (Failure ("Could not find existential witness for: " ++ Spec.formulaToString goal))

                FAnd p q ->
                    proveFormulaAuto depth ctx p b0
                        |> Result.andThen
                            (\( pIdx, b1 ) ->
                                proveFormulaAuto depth ctx q b1
                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NAndIntro pIdx qIdx) b2)
                            )

                FNot p ->
                    emitChecked (NAssume p) b0
                        |> Result.andThen
                            (\( hIdx, b1 ) ->
                                emitContradiction { ctx | hyps = ( p, hIdx ) :: ctx.hyps } FFalse b1
                                    |> Result.andThen (\( fIdx, b2 ) -> emitChecked (NDischarge p fIdx) b2)
                                    |> Result.andThen (\( impIdx, b3 ) -> emitChecked (NNotIntro p impIdx) b3)
                            )

                FOr p q ->
                    case proveFormulaAuto depth ctx p b0 of
                        Ok ( pIdx, b1 ) ->
                            emitChecked (NOrLeft q pIdx) b1

                        Err _ ->
                            proveFormulaAuto depth ctx q b0
                                |> Result.andThen (\( qIdx, b1 ) -> emitChecked (NOrRight p qIdx) b1)

                FFalse ->
                    emitContradiction ctx FFalse b0

                FEval a b ->
                    emitEvalChain 300 a b b0

                FEq _ _ ->
                    trySequence
                        [ \() -> emitContradiction ctx goal b0
                        , \() -> proveByCompute 400 ctx goal b0
                        , \() -> emitOmega ctx goal b0
                        , \() -> proveByHypRewriteAndCompute 6 ctx goal b0
                        , \() ->
                            if depth > 0 then
                                proveByCaseSplitAuto (depth - 1) ctx goal b0

                            else
                                Err (Failure ("Could not prove: " ++ Spec.formulaToString goal))
                        ]


proveByCompute : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByCompute fuel ctx goal b0 =
    case goal of
        FForAll x body ->
            proveByCompute fuel ctx body b0
                |> Result.andThen (\( bIdx, b1 ) -> emitChecked (NForAllIntro x bIdx) b1)

        FEq a b ->
            case emitComputeEq fuel a b b0 of
                Ok res ->
                    Ok res

                Err _ ->
                    proveByHypRewriteAndCompute 4 ctx goal b0

        FEval a b ->
            emitEvalChain fuel a b b0

        FTrue ->
            emitChecked NTrueIntro b0

        _ ->
            Err (Failure ("Cannot discharge non-equality goal by computation: " ++ Spec.formulaToString goal))


proveByHypRewriteAndCompute : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByHypRewriteAndCompute rounds ctx goal b0 =
    let
        eqHyps =
            extractEqualityHyps ctx.hyps b0
    in
    eqHyps
        |> Result.andThen
            (\( allEqHyps, bStart ) ->
                let
                    applyAll didChange remaining curGoal bAcc =
                        case remaining of
                            [] ->
                                case curGoal of
                                    FEq a b ->
                                        trySequence
                                            [ \() -> emitComputeEq 600 a b bAcc
                                            , \() ->
                                                if didChange && rounds > 1 then
                                                    proveByHypRewriteAndCompute (rounds - 1) ctx curGoal bAcc

                                                else
                                                    Err (Failure "No more rewrite rounds")
                                            , \() -> emitOmega ctx curGoal bAcc
                                            ]

                                    _ ->
                                        Err (Failure ("Could not prove after rewriting hypotheses: " ++ Spec.formulaToString curGoal))

                            ( eqIdx, a, b ) :: rest ->
                                if containsExprInFormula a curGoal then
                                    rewriteGoalWithEq eqIdx a b curGoal (\g2 bNext -> applyAll True rest g2 bNext) bAcc

                                else
                                    case curGoal of
                                        FEq l r ->
                                            let
                                                ( _, lRed ) =
                                                    reduceUntilContains bAcc.prog 400 a l

                                                ( _, rRed ) =
                                                    reduceUntilContains bAcc.prog 400 a r
                                            in
                                            if containsExpr a lRed || containsExpr a rRed then
                                                rewriteGoalWithEq eqIdx a b curGoal (\g2 bNext -> applyAll True rest g2 bNext) bAcc

                                            else
                                                -- Try simplifying self-eqs first in case `x == x` or `(x + 1) - 1` was blocking `a`
                                                case ( emitSimplifySelfEqsStop (Just a) 400 l bAcc, True ) of
                                                    ( Ok ( _, lSimp, bTmp ), _ ) ->
                                                        case emitSimplifySelfEqsStop (Just a) 400 r bTmp of
                                                            Ok ( _, rSimp, _ ) ->
                                                                if containsExpr a lSimp || containsExpr a rSimp then
                                                                    rewriteGoalWithEq eqIdx a b curGoal (\g2 bNext -> applyAll True rest g2 bNext) bAcc

                                                                else
                                                                    applyAll didChange rest curGoal bAcc

                                                            Err _ ->
                                                                applyAll didChange rest curGoal bAcc

                                                    ( Err _, _ ) ->
                                                        applyAll didChange rest curGoal bAcc

                                        _ ->
                                            applyAll didChange rest curGoal bAcc
                in
                applyAll False allEqHyps goal bStart
            )


{-| Extract direct equalities plus implied equalities from:

1.  `FEq (EPrim PEq [a, b]) (EBool True)` -> `FEq a b` (via `AxEqBoolTrue`)
2.  `FEq expr (EBool True)` that reduces via `NCompute` + `AxEqBoolRefl` to `FEq (EPrim PEq [a, b]) (EBool True)` -> `FEq a b`
3.  `FEq a b` where `a` and `b` reduce (optionally after rewriting with other hyps) to matching `ECtor c args1 == ECtor c args2` -> field equalities via `NCtorInj`!

-}
extractEqualityHyps : List ( Formula, Int ) -> Builder -> Result ProofError ( List ( Int, Expr, Expr ), Builder )
extractEqualityHyps hyps b0 =
    let
        rawEqs =
            List.filterMap
                (\( f, idx ) ->
                    case f of
                        FEq a b ->
                            Just ( idx, a, b )

                        _ ->
                            Nothing
                )
                hyps

        extractInjections eqIdx a b acc bAcc =
            case ( a, b ) of
                ( ECtor c1 xs, ECtor c2 ys ) ->
                    if c1 == c2 && List.length xs == List.length ys then
                        List.indexedMap (\i ( x, y ) -> ( i, x, y )) (List.map2 Tuple.pair xs ys)
                            |> List.foldl
                                (\( fi, x, y ) ( a2, b2 ) ->
                                    case emitChecked (NCtorInj fi eqIdx) b2 of
                                        Ok ( injIdx, b3 ) ->
                                            let
                                                a3 =
                                                    ( injIdx, x, y ) :: a2
                                            in
                                            extractInjections injIdx x y a3 b3

                                        Err _ ->
                                            ( a2, b2 )
                                )
                                ( acc, bAcc )

                    else
                        ( acc, bAcc )

                _ ->
                    ( acc, bAcc )

        rewriteAndReduceHyp eqIdx a b bAcc =
            let
                applyOther ( oIdx, u, v ) st =
                    if oIdx /= st.idx && containsExpr u st.lhs then
                        let
                            nextA =
                                replaceExprInExpr u v st.lhs

                            tmpl =
                                FEq (replaceExprInExpr u (EVar "$hrw") st.lhs) st.rhs
                        in
                        case emitChecked (NSubst "$hrw" tmpl oIdx st.idx) st.builder of
                            Ok ( newIdx, ba2 ) ->
                                { idx = newIdx, lhs = nextA, rhs = st.rhs, builder = ba2 }

                            Err _ ->
                                st

                    else
                        st

                rw1 =
                    List.foldl applyOther { idx = eqIdx, lhs = a, rhs = b, builder = bAcc } rawEqs

                rw =
                    List.foldl applyOther rw1 rawEqs

                ( fa, aRed ) =
                    reduceToNormal rw.builder.prog 200 rw.lhs

                ( fb, bRed ) =
                    reduceToNormal rw.builder.prog 200 rw.rhs
            in
            if aRed == rw.lhs && bRed == rw.rhs then
                rw

            else
                case
                    emitChecked (NCompute 0 fa aRed rw.lhs) rw.builder
                        |> Result.andThen (\( e1, b2 ) -> emitChecked (NTrans e1 rw.idx) b2)
                        |> Result.andThen
                            (\( t1, b3 ) ->
                                emitChecked (NCompute fb 0 rw.rhs bRed) b3
                                    |> Result.andThen (\( e2, b4 ) -> emitChecked (NTrans t1 e2) b4)
                            )
                of
                    Ok ( finIdx, b5 ) ->
                        { idx = finIdx, lhs = aRed, rhs = bRed, builder = b5 }

                    Err _ ->
                        rw

        expandOne ( f, idx ) ( acc, bAcc ) =
            case f of
                FEq a b ->
                    let
                        base =
                            ( idx, a, b ) :: acc
                    in
                    case ( a, b ) of
                        ( EPrim PEq [ x, y ], EBool True ) ->
                            case emitChecked (NIntAxiom (AxEqBoolTrue x y)) bAcc |> Result.andThen (\( ax, b1 ) -> emitChecked (NModusPonens ax idx) b1) of
                                Ok ( eqIdx, b2 ) ->
                                    ( ( eqIdx, x, y ) :: base, b2 )

                                Err _ ->
                                    ( base, bAcc )

                        ( _, EBool True ) ->
                            case emitSimplifySelfEqs 200 a bAcc of
                                Ok ( eqA, EPrim PEq [ x, y ], b1 ) ->
                                    case
                                        emitChecked (NSym eqA) b1
                                            |> Result.andThen (\( symA, b2 ) -> emitChecked (NTrans symA idx) b2)
                                            |> Result.andThen (\( peqIdx, b3 ) -> emitChecked (NIntAxiom (AxEqBoolTrue x y)) b3 |> Result.andThen (\( ax, b4 ) -> emitChecked (NModusPonens ax peqIdx) b4))
                                    of
                                        Ok ( eqXY, b5 ) ->
                                            case y of
                                                EVar _ ->
                                                    case emitChecked (NSym eqXY) b5 of
                                                        Ok ( symXY, b6 ) ->
                                                            ( ( symXY, y, x ) :: ( eqXY, x, y ) :: base, b6 )

                                                        Err _ ->
                                                            ( ( eqXY, x, y ) :: base, b5 )

                                                _ ->
                                                    ( ( eqXY, x, y ) :: base, b5 )

                                        Err _ ->
                                            ( base, bAcc )

                                _ ->
                                    ( base, bAcc )

                        _ ->
                            let
                                red =
                                    rewriteAndReduceHyp idx a b bAcc

                                withRed =
                                    if red.lhs /= a || red.rhs /= b then
                                        ( red.idx, red.lhs, red.rhs ) :: base

                                    else
                                        base
                            in
                            extractInjections red.idx red.lhs red.rhs withRed red.builder

                _ ->
                    ( acc, bAcc )

        ( collected, bFinal ) =
            List.foldl expandOne ( [], b0 ) hyps
    in
    Ok ( List.reverse collected, bFinal )


proveByCaseSplitAuto : Int -> ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByCaseSplitAuto depth ctx goal b0 =
    -- First rewrite any known equalities & simplify `(x + 1) - 1` / `x == x` so we see the true blocking expression!
    let
        ( simplifiedGoal, reducedHyps, bPre ) =
            prepareGoalForSplit ctx goal b0

        ctxPre =
            { ctx | hyps = reducedHyps }
    in
    -- 0. Try instantiating any `FForAll` induction hypotheses with case variables that actually appear in `simplifiedGoal`!
    case instantiateForAllHyps simplifiedGoal ctxPre bPre of
        ( extraHyps, bInst ) ->
            let
                ctxInst =
                    { ctxPre | hyps = extraHyps ++ ctxPre.hyps }
            in
            if not (List.isEmpty extraHyps) then
                case proveFormulaAuto depth ctxInst goal bInst of
                    Ok res ->
                        Ok res

                    Err _ ->
                        splitOnBlockingExpr depth ctxInst simplifiedGoal goal bInst

            else
                splitOnBlockingExpr depth ctxInst simplifiedGoal goal bInst


splitOnBlockingExpr : Int -> ProofCtx -> Formula -> Formula -> Builder -> Result ProofError ( Int, Builder )
splitOnBlockingExpr depth ctx simplifiedGoal origGoal b0 =
    -- 0. If a hypothesis asserts `Maybe.map _ scrut == Just _` where `scrut` is relevant to `simplifiedGoal`
    --    and isn't yet split into `Just _` / `Nothing`, case-split `scrut : Maybe` first!
    case findUnsplitMaybeMapHyp simplifiedGoal ctx of
        Just scrutExpr ->
            splitOnTotalExpr depth ctx "Maybe" scrutExpr origGoal b0

        Nothing ->
            -- 1. If a blocking `EIf` condition does NOT itself contain a blocking `ECase`, split the boolean condition first.
            --    Otherwise unpack the blocking `ECase` scrutinee first (e.g., `Theorem rec` inside `sameProgram`)!
            case findBlockingCondition ctx.prog simplifiedGoal of
                Just condExpr ->
                    case findBlockingCaseInExpr ctx.prog condExpr of
                        Just ( EVar vName, typeName ) ->
                            proveByStructuralInduct depth ctx vName origGoal b0
                                |> resultOrElse (\() -> splitOnTotalExpr depth ctx typeName (EVar vName) origGoal b0)

                        Just ( scrutExpr, typeName ) ->
                            splitOnTotalExpr depth ctx typeName scrutExpr origGoal b0

                        Nothing ->
                            let
                                hTFormula =
                                    FEq condExpr (EBool True)

                                hFFormula =
                                    FEq condExpr (EBool False)
                            in
                            emitChecked (NAssume hTFormula) b0
                                |> Result.andThen
                                    (\( hT, b1 ) ->
                                        proveFormulaAuto depth { ctx | hyps = ( hTFormula, hT ) :: ctx.hyps } origGoal b1
                                            |> Result.andThen
                                                (\( tIdx, b2 ) ->
                                                    emitChecked (NAssume hFFormula) b2
                                                        |> Result.andThen
                                                            (\( hF, b3 ) ->
                                                                proveFormulaAuto depth { ctx | hyps = ( hFFormula, hF ) :: ctx.hyps } origGoal b3
                                                                    |> Result.andThen (\( fIdx, b4 ) -> emitChecked (NBoolCases condExpr tIdx fIdx) b4)
                                                            )
                                                )
                                    )

                Nothing ->
                    -- 2. Look for a blocking `ECase scrut arms` (including total non-variable scrutinees like `Elm.stepTotal prog e` or `Check.replayReduce fuel prog next`!)
                    case findBlockingCaseScrut ctx.prog simplifiedGoal of
                        Just ( EVar vName, typeName ) ->
                            proveByStructuralInduct depth ctx vName origGoal b0
                                |> resultOrElse (\() -> splitOnTotalExpr depth ctx typeName (EVar vName) origGoal b0)

                        Just ( scrutExpr, typeName ) ->
                            splitOnTotalExpr depth ctx typeName scrutExpr origGoal b0

                        Nothing ->
                            -- 3. Try structural induction on any ADT parameter variable
                            let
                                candidates =
                                    findBlockingCaseVars ctx.prog simplifiedGoal
                                        ++ Dict.keys ctx.paramTypes
                            in
                            tryFirstCandidate
                                (\vName -> proveByStructuralInduct depth ctx vName origGoal b0)
                                (dedupStrings candidates)
                                (Failure ("Auto could not prove: " ++ Spec.formulaToString origGoal))


findUnsplitMaybeMapHyp : Formula -> ProofCtx -> Maybe Expr
findUnsplitMaybeMapHyp simplifiedGoal ctx =
    let
        goalVars =
            Spec.formulaFreeVars simplifiedGoal

        alreadySplit e =
            List.any
                (\( f, _ ) ->
                    case f of
                        FEq lhs (ECtor "Just" _) ->
                            lhs == e

                        FEq lhs (ECtor "Nothing" []) ->
                            lhs == e

                        _ ->
                            False
                )
                ctx.hyps
    in
    firstJust
        (\( f, _ ) ->
            case f of
                FEq (EApp (EApp (EVar "Maybe.map") _) scrut) (ECtor "Just" _) ->
                    case scrut of
                        ECtor "Just" _ ->
                            Nothing

                        ECtor "Nothing" [] ->
                            Nothing

                        _ ->
                            if
                                Elm.isTotalExpr ctx.prog scrut
                                    && not (alreadySplit scrut)
                                    && Set.isEmpty (Set.diff (Elm.freeVars scrut) goalVars)
                            then
                                Just scrut

                            else
                                Nothing

                _ ->
                    Nothing
        )
        ctx.hyps


splitOnTotalExpr : Int -> ProofCtx -> String -> Expr -> Formula -> Builder -> Result ProofError ( Int, Builder )
splitOnTotalExpr depth ctx typeName scrutExpr goal b0 =
    if not (Elm.isTotalExpr ctx.prog scrutExpr) then
        Err (Failure ("Cannot case-split non-total expression: " ++ Elm.exprToString scrutExpr))

    else
        case Dict.get typeName ctx.prog.types of
            Nothing ->
                Err (Failure ("Unknown ADT type for split: " ++ typeName))

            Just typeDecl ->
                let
                    hypsFree =
                        List.foldl (\( h, _ ) acc -> Set.union (Spec.formulaFreeVars h) acc) Set.empty ctx.hyps

                    baseAvoid =
                        Set.union hypsFree (Set.union (Elm.freeVars scrutExpr) (Spec.formulaFreeVars goal))

                    scVar =
                        freshIdent baseAvoid "$sc"

                    inductBody =
                        FImplies (FEq scrutExpr (EVar scVar)) goal

                    goCtors ctors cvAcc idxAcc bAcc =
                        case ctors of
                            [] ->
                                emitChecked
                                    (NInduct typeName scVar inductBody (List.reverse cvAcc) (List.reverse idxAcc))
                                    bAcc
                                    |> Result.andThen (\( faIdx, b1 ) -> emitChecked (NForAllElim scrutExpr faIdx) b1)
                                    |> Result.andThen
                                        (\( impIdx, b2 ) ->
                                            emitChecked (NRefl scrutExpr) b2
                                                |> Result.andThen (\( rIdx, b3 ) -> emitChecked (NModusPonens impIdx rIdx) b3)
                                        )

                            ctor :: rest ->
                                let
                                    avoid =
                                        Set.insert scVar baseAvoid

                                    ( vars, _ ) =
                                        List.foldl
                                            (\i ( vAcc, av ) ->
                                                let
                                                    v =
                                                        freshIdent av ("$f_" ++ String.fromInt i)
                                                in
                                                ( vAcc ++ [ v ], Set.insert v av )
                                            )
                                            ( [], avoid )
                                            (List.range 0 (ctor.arity - 1))

                                    patExpr =
                                        ECtor ctor.name (List.map EVar vars)

                                    brHyp =
                                        FEq scrutExpr patExpr
                                in
                                emitChecked (NAssume brHyp) bAcc
                                    |> Result.andThen
                                        (\( hIdx, b1 ) ->
                                            proveFormulaAuto depth { ctx | hyps = ( brHyp, hIdx ) :: ctx.hyps } goal b1
                                                |> Result.andThen (\( gIdx, b2 ) -> emitChecked (NDischarge brHyp gIdx) b2)
                                                |> Result.andThen (\( impIdx, b3 ) -> goCtors rest (( ctor.name, vars ) :: cvAcc) (impIdx :: idxAcc) b3)
                                        )
                in
                goCtors typeDecl.ctors [] [] b0


prepareGoalForSplit : ProofCtx -> Formula -> Builder -> ( Formula, List ( Formula, Int ), Builder )
prepareGoalForSplit ctx goal b0 =
    let
        eqRewrites =
            List.concatMap
                (\( f, _ ) ->
                    case f of
                        FEq a b ->
                            let
                                ( _, aRed ) =
                                    reduceToNormal ctx.prog 50 a
                            in
                            if aRed /= a then
                                [ ( a, b ), ( aRed, b ) ]

                            else
                                [ ( a, b ) ]

                        _ ->
                            []
                )
                ctx.hyps

        simpExprOne e =
            let
                e1 =
                    List.foldl (\( a, b ) acc -> replaceExprInExpr a b acc) e eqRewrites

                e2 =
                    Check.reduce 200 ctx.prog e1

                e3 =
                    case findSelfEqSubterm e2 of
                        Just x ->
                            replaceExprInExpr (EPrim PEq [ x, x ]) (EBool True) e2

                        Nothing ->
                            e2

                e4 =
                    case findAddSubSubterm e3 of
                        Just ( x, k ) ->
                            replaceExprInExpr (EPrim PSub [ EPrim PAdd [ x, k ], k ]) x e3

                        Nothing ->
                            e3
            in
            Check.reduce 200 ctx.prog e4

        applySimp e =
            e |> simpExprOne |> simpExprOne |> simpExprOne

        simpGoal =
            case goal of
                FEq l r ->
                    FEq (applySimp l) (applySimp r)

                _ ->
                    goal
    in
    ( simpGoal, ctx.hyps, b0 )


instantiateForAllHyps : Formula -> ProofCtx -> Builder -> ( List ( Formula, Int ), Builder )
instantiateForAllHyps simplifiedGoal ctx b0 =
    let
        goalVars =
            Spec.formulaFreeVars simplifiedGoal

        forAllHyps =
            List.filterMap
                (\( f, idx ) ->
                    case f of
                        FForAll x body ->
                            Just ( x, body, idx )

                        _ ->
                            Nothing
                )
                ctx.hyps

        candidateVars =
            List.concatMap
                (\( f, _ ) ->
                    case f of
                        FEq _ (ECtor _ args) ->
                            List.filterMap
                                (\a ->
                                    case a of
                                        EVar v ->
                                            if Set.member v goalVars then
                                                Just (EVar v)

                                            else
                                                Nothing

                                        _ ->
                                            Nothing
                                )
                                args

                        _ ->
                            []
                )
                ctx.hyps

        go pairs acc bAcc =
            case pairs of
                [] ->
                    ( acc, bAcc )

                ( ( x, body, idx ), witness ) :: rest ->
                    let
                        instF =
                            Spec.substFormula x witness body
                    in
                    if findHyp instF ctx.hyps /= Nothing || findHyp instF acc /= Nothing then
                        go rest acc bAcc

                    else
                        case emitChecked (NForAllElim witness idx) bAcc of
                            Ok ( instIdx, b1 ) ->
                                go rest (( instF, instIdx ) :: acc) b1

                            Err _ ->
                                go rest acc bAcc

        allPairs =
            List.concatMap (\fa -> List.map (\w -> ( fa, w )) candidateVars) forAllHyps
    in
    go allPairs [] b0


findBlockingCaseScrut : Program -> Formula -> Maybe ( Expr, String )
findBlockingCaseScrut prog goal =
    case goal of
        FEq a b ->
            findBlockingCaseInExpr prog a |> maybeOrElse (\() -> findBlockingCaseInExpr prog b)

        _ ->
            Nothing


findBlockingCaseInExpr : Program -> Expr -> Maybe ( Expr, String )
findBlockingCaseInExpr prog e =
    case e of
        ECase scrut arms ->
            findBlockingCaseInExpr prog scrut
                |> maybeOrElse
                    (\() ->
                        inferTypeFromLoweredArms prog arms
                            |> Maybe.map (\t -> ( scrut, t ))
                    )

        EApp f a ->
            findBlockingCaseInExpr prog f |> maybeOrElse (\() -> findBlockingCaseInExpr prog a)

        ECtor _ args ->
            firstJust (findBlockingCaseInExpr prog) args

        ERecord fs ->
            firstJust (\( _, v ) -> findBlockingCaseInExpr prog v) fs

        EAccess r _ ->
            findBlockingCaseInExpr prog r

        EPrim _ args ->
            firstJust (findBlockingCaseInExpr prog) args

        EIf c t f ->
            findBlockingCaseInExpr prog c
                |> maybeOrElse (\() -> findBlockingCaseInExpr prog t)
                |> maybeOrElse (\() -> findBlockingCaseInExpr prog f)

        _ ->
            Nothing


resultOrElse : (() -> Result e a) -> Result e a -> Result e a
resultOrElse fallback res =
    case res of
        Ok _ ->
            res

        Err _ ->
            fallback ()


proveByStructuralInduct : Int -> ProofCtx -> String -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveByStructuralInduct depth ctx varName goal b0 =
    let
        maybeType =
            Dict.get varName ctx.paramTypes
                |> Maybe.andThen
                    (\t ->
                        if Dict.member t ctx.prog.types then
                            Just t

                        else
                            Nothing
                    )
                |> (\m ->
                        case m of
                            Just t ->
                                Just t

                            Nothing ->
                                inferVarTypeFromBlockingCase ctx.prog varName goal
                   )
    in
    case maybeType of
        Nothing ->
            Err (Failure ("Cannot determine ADT type of `" ++ varName ++ "` for structural induction"))

        Just "Bool" ->
            let
                hTFormula =
                    FEq (EVar varName) (EBool True)

                hFFormula =
                    FEq (EVar varName) (EBool False)
            in
            emitChecked (NAssume hTFormula) b0
                |> Result.andThen
                    (\( hT, b1 ) ->
                        proveFormulaAuto depth { ctx | hyps = ( hTFormula, hT ) :: ctx.hyps } goal b1
                            |> Result.andThen
                                (\( tIdx, b2 ) ->
                                    emitChecked (NAssume hFFormula) b2
                                        |> Result.andThen
                                            (\( hF, b3 ) ->
                                                proveFormulaAuto depth { ctx | hyps = ( hFFormula, hF ) :: ctx.hyps } goal b3
                                                    |> Result.andThen (\( fIdx, b4 ) -> emitChecked (NBoolCases (EVar varName) tIdx fIdx) b4)
                                            )
                                )
                    )

        Just typeName ->
            case Dict.get typeName ctx.prog.types of
                Nothing ->
                    Err (Failure ("Unknown ADT type `" ++ typeName ++ "`"))

                Just typeDecl ->
                    -- Discharge any hypotheses mentioning `varName` before NInduct, then re-apply after!
                    let
                        ( dependentHyps, independentHyps ) =
                            List.partition (\( f, _ ) -> Set.member varName (Spec.formulaFreeVars f)) ctx.hyps

                        inductBody =
                            List.foldr (\( f, _ ) acc -> FImplies f acc) goal dependentHyps

                        goCtors ctors cvAcc idxAcc bAcc =
                            case ctors of
                                [] ->
                                    emitChecked
                                        (NInduct typeName varName inductBody (List.reverse cvAcc) (List.reverse idxAcc))
                                        bAcc
                                        |> Result.andThen
                                            (\( faIdx, b1 ) ->
                                                emitChecked (NForAllElim (EVar varName) faIdx) b1
                                                    |> Result.andThen
                                                        (\( instIdx, b2 ) ->
                                                            List.foldl
                                                                (\( _, hIdx ) res ->
                                                                    res |> Result.andThen (\( curIdx, ba ) -> emitChecked (NModusPonens curIdx hIdx) ba)
                                                                )
                                                                (Ok ( instIdx, b2 ))
                                                                dependentHyps
                                                        )
                                            )

                                ctor :: rest ->
                                    let
                                        hypsFree =
                                            List.foldl (\( h, _ ) acc -> Set.union (Spec.formulaFreeVars h) acc) Set.empty independentHyps

                                        avoid =
                                            Set.insert varName (Set.union hypsFree (Spec.formulaFreeVars inductBody))

                                        ( vars, _ ) =
                                            List.foldl
                                                (\i ( vAcc, av ) ->
                                                    let
                                                        v =
                                                            freshIdent av ("$v_" ++ String.fromInt i)
                                                    in
                                                    ( vAcc ++ [ v ], Set.insert v av )
                                                )
                                                ( [], avoid )
                                                (List.range 0 (ctor.arity - 1))

                                        patExpr =
                                            ECtor ctor.name (List.map EVar vars)

                                        branchGoal =
                                            Spec.substFormula varName patExpr inductBody

                                        recVars =
                                            ctor.recFields |> List.filterMap (\i -> listAt i vars)

                                        ( ihHyps, b1 ) =
                                            List.foldl
                                                (\rv ( ha, ba ) ->
                                                    let
                                                        ihF =
                                                            Spec.substFormula varName (EVar rv) inductBody
                                                    in
                                                    case emitChecked (NAssume ihF) ba of
                                                        Ok ( ihIdx, ba2 ) ->
                                                            ( ( ihF, ihIdx ) :: ha, ba2 )

                                                        Err _ ->
                                                            ( ha, ba )
                                                )
                                                ( [], bAcc )
                                                recVars

                                        ctxBranch =
                                            { ctx | hyps = ihHyps ++ independentHyps }
                                    in
                                    proveFormulaAuto depth ctxBranch branchGoal b1
                                        |> Result.andThen
                                            (\( brIdx, b2 ) ->
                                                goCtors rest (( ctor.name, vars ) :: cvAcc) (brIdx :: idxAcc) b2
                                            )
                    in
                    goCtors typeDecl.ctors [] [] b0


findBlockingCondition : Program -> Formula -> Maybe Expr
findBlockingCondition prog goal =
    case goal of
        FEq a b ->
            let
                ( _, aRed ) =
                    reduceToNormal prog 150 a

                ( _, bRed ) =
                    reduceToNormal prog 150 b
            in
            firstIfCond aRed |> maybeOrElse (\() -> firstIfCond bRed)

        _ ->
            Nothing


firstIfCond : Expr -> Maybe Expr
firstIfCond expr =
    case expr of
        EIf c _ _ ->
            case c of
                EBool _ ->
                    Nothing

                _ ->
                    Just c

        EPrim PAnd [ a, _ ] ->
            case a of
                EBool _ ->
                    Nothing

                _ ->
                    firstIfCond a |> maybeOrElse (\() -> Just a)

        EPrim POr [ a, _ ] ->
            case a of
                EBool _ ->
                    Nothing

                _ ->
                    firstIfCond a |> maybeOrElse (\() -> Just a)

        EPrim _ args ->
            firstJust firstIfCond args

        ECtor _ args ->
            firstJust firstIfCond args

        EApp f a ->
            firstIfCond f |> maybeOrElse (\() -> firstIfCond a)

        ECase s _ ->
            firstIfCond s

        EAccess r _ ->
            firstIfCond r

        _ ->
            Nothing


findBlockingCaseVars : Program -> Formula -> List String
findBlockingCaseVars prog goal =
    case goal of
        FEq a b ->
            collectCaseVars (Check.reduce 100 prog a) ++ collectCaseVars (Check.reduce 100 prog b)

        _ ->
            []


collectCaseVars : Expr -> List String
collectCaseVars expr =
    case expr of
        ECase (EVar v) _ ->
            [ v ]

        ECase s arms ->
            collectCaseVars s ++ List.concatMap (\( _, body ) -> collectCaseVars body) arms

        EApp f a ->
            collectCaseVars f ++ collectCaseVars a

        ECtor _ args ->
            List.concatMap collectCaseVars args

        EPrim _ args ->
            List.concatMap collectCaseVars args

        EIf c t f ->
            collectCaseVars c ++ collectCaseVars t ++ collectCaseVars f

        EAccess r _ ->
            collectCaseVars r

        _ ->
            []


inferVarTypeFromBlockingCase : Program -> String -> Formula -> Maybe String
inferVarTypeFromBlockingCase prog varName goal =
    let
        findInExpr e =
            case e of
                ECase (EVar v) arms ->
                    if v == varName then
                        inferTypeFromLoweredArms prog arms

                    else
                        Nothing

                ECase s arms ->
                    findInExpr s |> maybeOrElse (\() -> firstJust (\( _, b ) -> findInExpr b) arms)

                EApp f a ->
                    findInExpr f |> maybeOrElse (\() -> findInExpr a)

                ECtor _ args ->
                    firstJust findInExpr args

                EPrim _ args ->
                    firstJust findInExpr args

                EIf c t f ->
                    findInExpr c |> maybeOrElse (\() -> findInExpr t) |> maybeOrElse (\() -> findInExpr f)

                _ ->
                    Nothing
    in
    case goal of
        FEq a b ->
            findInExpr (Check.reduce 100 prog a) |> maybeOrElse (\() -> findInExpr (Check.reduce 100 prog b))

        _ ->
            Nothing


inferTypeFromLoweredArms : Program -> List ( Pattern, Expr ) -> Maybe String
inferTypeFromLoweredArms prog arms =
    let
        ctorNames =
            List.filterMap
                (\( pat, _ ) ->
                    case pat of
                        PCtor c _ ->
                            Just c

                        _ ->
                            Nothing
                )
                arms
    in
    Dict.toList prog.types
        |> List.filterMap
            (\( tName, tDecl ) ->
                let
                    names =
                        List.map .name tDecl.ctors
                in
                if not (List.isEmpty ctorNames) && List.all (\c -> List.member c names) ctorNames then
                    Just tName

                else
                    Nothing
            )
        |> List.head



-- CONTRADICTION ENGINE (`impossible` / `discriminate`)


emitContradiction : ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
emitContradiction ctx goal b0 =
    let
        findAfterRewrite hyps =
            let
                eqHyps =
                    List.filterMap
                        (\( f, idx ) ->
                            case f of
                                FEq a b ->
                                    Just ( idx, a, b )

                                _ ->
                                    Nothing
                        )
                        hyps

                tryPair ( i1, a, b ) ( i2, u, v ) =
                    if i1 /= i2 && containsExpr u a then
                        let
                            nextA =
                                replaceExprInExpr u v a

                            ( fa, aRed ) =
                                reduceToNormal b0.prog 200 nextA

                            ( fb, bRed ) =
                                reduceToNormal b0.prog 200 b
                        in
                        if Elm.headsDistinct aRed bRed then
                            let
                                tmpl =
                                    FEq (replaceExprInExpr u (EVar "$crw") a) b
                            in
                            emitChecked (NSubst "$crw" tmpl i2 i1) b0
                                |> Result.andThen
                                    (\( rwIdx, b1 ) ->
                                        emitChecked (NCompute 0 fa aRed nextA) b1
                                            |> Result.andThen (\( e1, b2 ) -> emitChecked (NTrans e1 rwIdx) b2)
                                            |> Result.andThen
                                                (\( t1, b3 ) ->
                                                    emitChecked (NCompute fb 0 b bRed) b3
                                                        |> Result.andThen (\( e2, b4 ) -> emitChecked (NTrans t1 e2) b4)
                                                        |> Result.andThen (\( fin, b5 ) -> emitChecked (NCtorDisj fin) b5)
                                                        |> Result.andThen (\( fIdx, b6 ) -> emitChecked (NExFalso goal fIdx) b6)
                                                )
                                    )

                        else
                            Err (Failure "No rewrite contradiction")

                    else
                        Err (Failure "No rewrite match")

                pairs =
                    List.concatMap (\p1 -> List.map (\p2 -> ( p1, p2 )) eqHyps) eqHyps
            in
            tryFirstCandidate (\( p1, p2 ) -> tryPair p1 p2) pairs (Failure "No contradiction found in local hypotheses")

        findDirect hyps =
            case hyps of
                [] ->
                    findAfterRewrite ctx.hyps

                ( FFalse, idx ) :: _ ->
                    emitChecked (NExFalso goal idx) b0

                ( FEq a b, idx ) :: rest ->
                    let
                        ( fa, aRed ) =
                            reduceToNormal b0.prog 200 a

                        ( fb, bRed ) =
                            reduceToNormal b0.prog 200 b
                    in
                    if Elm.headsDistinct aRed bRed then
                        emitChecked (NCompute 0 fa aRed a) b0
                            |> Result.andThen
                                (\( eq1, b1 ) ->
                                    emitChecked (NCompute fb 0 b bRed) b1
                                        |> Result.andThen
                                            (\( eq2, b2 ) ->
                                                emitChecked (NTrans eq1 idx) b2
                                                    |> Result.andThen (\( eq12, b3 ) -> emitChecked (NTrans eq12 eq2) b3)
                                                    |> Result.andThen (\( eqFin, b4 ) -> emitChecked (NCtorDisj eqFin) b4)
                                                    |> Result.andThen (\( fIdx, b5 ) -> emitChecked (NExFalso goal fIdx) b5)
                                            )
                                )

                    else
                        -- Check for complementary equality hypothesis: `a == True` vs `a == False`
                        case findConflictingEq aRed bRed rest b0 of
                            Just hit ->
                                -- aRed == bRed and hit.aRed == hit.bRed where aRed == hit.aRed and headsDistinct bRed hit.bRed
                                emitChecked (NCompute 0 fa aRed a) hit.builder
                                    |> Result.andThen
                                        (\( e1, b2 ) ->
                                            emitChecked (NCompute fb 0 b bRed) b2
                                                |> Result.andThen (\( e2, b3 ) -> emitChecked (NTrans e1 idx) b3 |> Result.andThen (\( t1, b4 ) -> emitChecked (NTrans t1 e2) b4))
                                                |> Result.andThen
                                                    (\( arBr, b5 ) ->
                                                        emitChecked (NCompute 0 hit.fa hit.aRed (fstEq hit.otherIdx b5)) b5
                                                            |> Result.andThen
                                                                (\( o1, b6 ) ->
                                                                    emitChecked (NCompute hit.fb 0 (sndEq hit.otherIdx b6) hit.bRed) b6
                                                                        |> Result.andThen (\( o2, b7 ) -> emitChecked (NTrans o1 hit.otherIdx) b7 |> Result.andThen (\( t2, b8 ) -> emitChecked (NTrans t2 o2) b8))
                                                                        |> Result.andThen
                                                                            (\( arBr2, b9 ) ->
                                                                                emitChecked (NSym arBr) b9
                                                                                    |> Result.andThen (\( sym1, b10 ) -> emitChecked (NTrans sym1 arBr2) b10)
                                                                                    |> Result.andThen (\( conflict, b11 ) -> emitChecked (NCtorDisj conflict) b11)
                                                                                    |> Result.andThen (\( fIdx, b12 ) -> emitChecked (NExFalso goal fIdx) b12)
                                                                            )
                                                                )
                                                    )
                                        )

                            Nothing ->
                                findDirect rest

                ( FNot p, nIdx ) :: rest ->
                    case findHyp p ctx.hyps of
                        Just pIdx ->
                            emitChecked (NNotElim nIdx pIdx) b0
                                |> Result.andThen (\( fIdx, b1 ) -> emitChecked (NExFalso goal fIdx) b1)

                        Nothing ->
                            findDirect rest

                _ :: rest ->
                    findDirect rest
    in
    findDirect ctx.hyps


fstEq : Int -> Builder -> Expr
fstEq idx b =
    case Array.get idx b.facts |> Maybe.map .conclusion of
        Just (FEq a _) ->
            a

        _ ->
            EUnit


sndEq : Int -> Builder -> Expr
sndEq idx b =
    case Array.get idx b.facts |> Maybe.map .conclusion of
        Just (FEq _ y) ->
            y

        _ ->
            EUnit


type alias ConflictHit =
    { otherIdx : Int
    , builder : Builder
    , fa : Int
    , aRed : Expr
    , fb : Int
    , bRed : Expr
    }


findConflictingEq : Expr -> Expr -> List ( Formula, Int ) -> Builder -> Maybe ConflictHit
findConflictingEq targetL targetR hyps b =
    case hyps of
        [] ->
            Nothing

        ( FEq a b2, idx ) :: rest ->
            let
                ( fa, aRed ) =
                    reduceToNormal b.prog 150 a

                ( fb, bRed ) =
                    reduceToNormal b.prog 150 b2
            in
            if aRed == targetL && Elm.headsDistinct targetR bRed then
                Just
                    { otherIdx = idx
                    , builder = b
                    , fa = fa
                    , aRed = aRed
                    , fb = fb
                    , bRed = bRed
                    }

            else
                findConflictingEq targetL targetR rest b

        _ :: rest ->
            findConflictingEq targetL targetR rest b



-- CERTIFIED LINEAR INTEGER ARITHMETIC (`omega`) — ZERO TRUSTED ORACLE!


emitOmega : ProofCtx -> Formula -> Builder -> Result ProofError ( Int, Builder )
emitOmega ctx goal b0 =
    case goal of
        FAnd p q ->
            emitOmega ctx p b0
                |> Result.andThen
                    (\( pIdx, b1 ) ->
                        emitOmega ctx q b1
                            |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NAndIntro pIdx qIdx) b2)
                    )

        FImplies p q ->
            emitChecked (NAssume p) b0
                |> Result.andThen
                    (\( hIdx, b1 ) ->
                        emitOmega { ctx | hyps = ( p, hIdx ) :: ctx.hyps } q b1
                            |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                    )

        FEq (EPrim PGt [ a, b ]) (EBool True) ->
            -- Rewrite `a > b` to `b < a` via AxGtToLt
            emitChecked (NIntAxiom (AxGtToLt a b)) b0
                |> Result.andThen
                    (\( axIdx, b1 ) ->
                        emitOmega ctx (FEq (EPrim PLt [ b, a ]) (EBool True)) b1
                            |> Result.andThen (\( ltIdx, b2 ) -> emitChecked (NTrans axIdx ltIdx) b2)
                    )

        FEq (EPrim PGe [ a, b ]) (EBool True) ->
            -- Rewrite `a >= b` to `b <= a` via AxGeToLe
            emitChecked (NIntAxiom (AxGeToLe a b)) b0
                |> Result.andThen
                    (\( axIdx, b1 ) ->
                        emitOmega ctx (FEq (EPrim PLe [ b, a ]) (EBool True)) b1
                            |> Result.andThen (\( leIdx, b2 ) -> emitChecked (NTrans axIdx leIdx) b2)
                    )

        FEq (EPrim PLt [ a, b ]) (EBool True) ->
            -- Reduce `a < b` to `a + 1 <= b` via AxLeSuccToLt!
            emitOmega ctx (FEq (EPrim PLe [ EPrim PAdd [ a, EInt 1 ], b ]) (EBool True)) b0
                |> Result.andThen
                    (\( leIdx, b1 ) ->
                        emitChecked (NIntAxiom (AxLeSuccToLt a b)) b1
                            |> Result.andThen (\( axIdx, b2 ) -> emitChecked (NModusPonens axIdx leIdx) b2)
                    )

        FEq (EPrim PLe [ a, b ]) (EBool True) ->
            proveLeWithOmega ctx a b b0

        FEq a b ->
            -- Try proving linear algebraic equality `a == b` by canonical normalization!
            emitLinearEq ctx a b b0

        _ ->
            Err (Failure ("omega cannot handle non-arithmetic goal: " ++ Spec.formulaToString goal))


proveLeWithOmega : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveLeWithOmega ctx rawA rawB b0 =
    -- First rewrite both sides with equality hyps (`xs == x :: xt`, etc.) and reduce!
    expandHypFacts ctx b0
        |> Result.andThen
            (\( derivedHyps, b1 ) ->
                let
                    ctx2 =
                        { ctx | hyps = derivedHyps ++ ctx.hyps }
                in
                rewriteExprWithEqHyps ctx2.hyps rawA b1
                    |> Result.andThen
                        (\( eqAIdx, a1, b2 ) ->
                            rewriteExprWithEqHyps ctx2.hyps rawB b2
                                |> Result.andThen
                                    (\( eqBIdx, b1Expr, b3 ) ->
                                        let
                                            ( fa, a2 ) =
                                                reduceToNormal b3.prog 150 a1

                                            ( fb, b2Expr ) =
                                                reduceToNormal b3.prog 150 b1Expr
                                        in
                                        emitChecked (NCompute fa 0 a1 a2) b3
                                            |> Result.andThen
                                                (\( redAIdx, b4 ) ->
                                                    emitChecked (NTrans eqAIdx redAIdx) b4
                                                        |> Result.andThen
                                                            (\( fullAIdx, b5 ) ->
                                                                emitChecked (NCompute fb 0 b1Expr b2Expr) b5
                                                                    |> Result.andThen
                                                                        (\( redBIdx, b6 ) ->
                                                                            emitChecked (NTrans eqBIdx redBIdx) b6
                                                                                |> Result.andThen
                                                                                    (\( fullBIdx, b7 ) ->
                                                                                        proveReducedLe ctx2 a2 b2Expr b7
                                                                                            |> Result.andThen
                                                                                                (\( leCoreIdx, b8 ) ->
                                                                                                    -- Transport `a2 <= b2Expr == True` back to `rawA <= rawB == True`
                                                                                                    transportLeEq fullAIdx fullBIdx rawA a2 rawB b2Expr leCoreIdx b8
                                                                                                )
                                                                                    )
                                                                        )
                                                            )
                                                )
                                    )
                        )
            )


transportLeEq : Int -> Int -> Expr -> Expr -> Expr -> Expr -> Int -> Builder -> Result ProofError ( Int, Builder )
transportLeEq fullAIdx fullBIdx _ a2 rawB b2 leCoreIdx b0 =
    emitChecked (NSym fullAIdx) b0
        |> Result.andThen
            (\( symA, b1 ) ->
                emitChecked (NSubst "$la" (FEq (EPrim PLe [ EVar "$la", b2 ]) (EBool True)) symA leCoreIdx) b1
                    |> Result.andThen
                        (\( step1, b2_ ) ->
                            emitChecked (NSym fullBIdx) b2_
                                |> Result.andThen
                                    (\( symB, b3 ) ->
                                        let
                                            a1 =
                                                case Array.get fullAIdx b3.facts |> Maybe.map .conclusion of
                                                    Just (FEq origA _) ->
                                                        origA

                                                    _ ->
                                                        a2
                                        in
                                        emitChecked (NSubst "$lb" (FEq (EPrim PLe [ a1, EVar "$lb" ]) (EBool True)) symB step1) b3
                                    )
                        )
            )


proveReducedLe : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveReducedLe ctx a b b0 =
    let
        goal =
            FEq (EPrim PLe [ a, b ]) (EBool True)
    in
    trySequence
        [ \() ->
            -- 0. Direct hit in hypotheses
            case findHyp goal ctx.hyps of
                Just idx ->
                    Ok ( idx, b0 )

                Nothing ->
                    Err (Failure "Not direct hyp")
        , \() ->
            -- 1. Pure computation (`0 <= 1`, `3 <= 5`, etc.)
            emitComputeEq 50 (EPrim PLe [ a, b ]) (EBool True) b0
        , \() ->
            -- 2. Linear normalization comparison: `norm(a)` vs `norm(b)`
            emitNormalizeLinear a b0
                |> Result.andThen
                    (\( normAIdx, normA, b1 ) ->
                        emitNormalizeLinear b b1
                            |> Result.andThen
                                (\( normBIdx, normB, b2 ) ->
                                    proveNormalizedLe ctx normA normB b2
                                        |> Result.andThen
                                            (\( normLeIdx, b3 ) ->
                                                transportLeEq normAIdx normBIdx a normA b normB normLeIdx b3
                                            )
                                )
                    )
        , \() ->
            -- 3. Transitivity chain over known `<=` facts in `ctx.hyps`
            proveLeByTransitivity ctx a b b0
        ]


proveNormalizedLe : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveNormalizedLe ctx normA normB b0 =
    let
        ( atomsA, cA ) =
            splitLinearSum normA

        ( atomsB, cB ) =
            splitLinearSum normB
    in
    if normA == normB then
        emitChecked (NIntAxiom (AxLeRefl normA)) b0

    else if atomsA == atomsB && cA <= cB then
        -- Prove `cA <= cB == True` by NCompute, then lift by adding each shared atom via AxLeAddMono!
        liftConstantLe atomsA cA cB normA normB b0

    else if List.isEmpty atomsA && cA <= cB && not (List.isEmpty atomsB) then
        -- Prove `cA <= sum(atomsB) + cB` when every atom in `atomsB` is provably `0 <= atom`!
        proveZeroLeSum atomsB ctx b0
            |> Result.andThen
                (\( sumNonNegIdx, sumExpr, b1 ) ->
                    -- We have `0 <= sumExpr`. Add `cB`: `0 + cB <= sumExpr + cB`, plus `cA <= cB`!
                    if cB == 0 then
                        if cA == 0 then
                            emitLinearEq ctx sumExpr normB b1
                                |> Result.andThen
                                    (\( eqS, b2 ) ->
                                        emitChecked (NSubst "$s" (FEq (EPrim PLe [ EInt 0, EVar "$s" ]) (EBool True)) eqS sumNonNegIdx) b2
                                    )

                        else
                            emitComputeEq 20 (EPrim PLe [ EInt cA, EInt 0 ]) (EBool True) b1
                                |> Result.andThen
                                    (\( cLe0, b2 ) ->
                                        emitChecked (NAndIntro cLe0 sumNonNegIdx) b2
                                            |> Result.andThen (\( conj, b3 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt cA) (EInt 0) sumExpr)) b3 |> Result.andThen (\( tr, b4 ) -> emitChecked (NModusPonens tr conj) b4))
                                            |> Result.andThen
                                                (\( cLeS, b5 ) ->
                                                    emitLinearEq ctx sumExpr normB b5
                                                        |> Result.andThen (\( eqS, b6 ) -> emitChecked (NSubst "$s" (FEq (EPrim PLe [ EInt cA, EVar "$s" ]) (EBool True)) eqS cLeS) b6)
                                                )
                                    )

                    else
                        emitChecked (NIntAxiom (AxLeAddMono (EInt 0) sumExpr (EInt cB))) b1
                            |> Result.andThen (\( axM, b2 ) -> emitChecked (NModusPonens axM sumNonNegIdx) b2)
                            |> Result.andThen
                                (\( addIdx, b3 ) ->
                                    emitComputeEq 20 (EPrim PAdd [ EInt 0, EInt cB ]) (EInt cB) b3
                                        |> Result.andThen (\( zEq, b4 ) -> emitChecked (NSubst "$z" (FEq (EPrim PLe [ EVar "$z", EPrim PAdd [ sumExpr, EInt cB ] ]) (EBool True)) zEq addIdx) b4)
                                        |> Result.andThen
                                            (\( cbLeSum, b5 ) ->
                                                emitComputeEq 20 (EPrim PLe [ EInt cA, EInt cB ]) (EBool True) b5
                                                    |> Result.andThen (\( caLeCb, b6 ) -> emitChecked (NAndIntro caLeCb cbLeSum) b6)
                                                    |> Result.andThen (\( conj, b7 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt cA) (EInt cB) (EPrim PAdd [ sumExpr, EInt cB ]))) b7 |> Result.andThen (\( tr, b8 ) -> emitChecked (NModusPonens tr conj) b8))
                                                    |> Result.andThen
                                                        (\( finIdx, b9 ) ->
                                                            emitLinearEq ctx (EPrim PAdd [ sumExpr, EInt cB ]) normB b9
                                                                |> Result.andThen (\( eqS, b10 ) -> emitChecked (NSubst "$s" (FEq (EPrim PLe [ EInt cA, EVar "$s" ]) (EBool True)) eqS finIdx) b10)
                                                        )
                                            )
                                )
                )

    else
        -- Try subtracting common atoms or checking `ctx.hyps` via normalized edges
        proveLeByTransitivity ctx normA normB b0


liftConstantLe : List Expr -> Int -> Int -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
liftConstantLe atoms cA cB targetA targetB b0 =
    let
        go remaining curL curR curIdx bAcc =
            case remaining of
                [] ->
                    emitLinearEq (emptyCtx bAcc.prog) curL targetA bAcc
                        |> Result.andThen
                            (\( eqL, b1 ) ->
                                emitLinearEq (emptyCtx b1.prog) curR targetB b1
                                    |> Result.andThen
                                        (\( eqR, b2 ) ->
                                            emitChecked (NSubst "$l" (FEq (EPrim PLe [ EVar "$l", curR ]) (EBool True)) eqL curIdx) b2
                                                |> Result.andThen (\( s1, b3 ) -> emitChecked (NSubst "$r" (FEq (EPrim PLe [ targetA, EVar "$r" ]) (EBool True)) eqR s1) b3)
                                        )
                            )

                atom :: rest ->
                    emitChecked (NIntAxiom (AxLeAddMono curL curR atom)) bAcc
                        |> Result.andThen (\( axM, b1 ) -> emitChecked (NModusPonens axM curIdx) b1)
                        |> Result.andThen (\pair -> go rest (EPrim PAdd [ curL, atom ]) (EPrim PAdd [ curR, atom ]) (Tuple.first pair) (Tuple.second pair))
    in
    emitComputeEq 20 (EPrim PLe [ EInt cA, EInt cB ]) (EBool True) b0
        |> Result.andThen (\( baseIdx, b1 ) -> go atoms (EInt cA) (EInt cB) baseIdx b1)


proveZeroLeSum : List Expr -> ProofCtx -> Builder -> Result ProofError ( Int, Expr, Builder )
proveZeroLeSum atoms ctx b0 =
    case atoms of
        [] ->
            emitComputeEq 10 (EPrim PLe [ EInt 0, EInt 0 ]) (EBool True) b0
                |> Result.map (\( idx, b1 ) -> ( idx, EInt 0, b1 ))

        [ a ] ->
            proveAtomNonNeg ctx a b0
                |> Result.map (\( idx, b1 ) -> ( idx, a, b1 ))

        a :: rest ->
            proveAtomNonNeg ctx a b0
                |> Result.andThen
                    (\( aIdx, b1 ) ->
                        proveZeroLeSum rest ctx b1
                            |> Result.andThen
                                (\( rIdx, rExpr, b2 ) ->
                                    -- From `0 <= a` and `0 <= rExpr`:
                                    -- `0 + rExpr <= a + rExpr` (AxLeAddMono), `0 + rExpr == rExpr` (AxAddZeroLeft),
                                    -- then `AxLeTrans 0 rExpr (a + rExpr)`!
                                    emitChecked (NIntAxiom (AxLeAddMono (EInt 0) a rExpr)) b2
                                        |> Result.andThen (\( axM, b3 ) -> emitChecked (NModusPonens axM aIdx) b3)
                                        |> Result.andThen
                                            (\( monoIdx, b4 ) ->
                                                emitChecked (NIntAxiom (AxAddZeroLeft rExpr)) b4
                                                    |> Result.andThen (\( zEq, b5 ) -> emitChecked (NSubst "$z" (FEq (EPrim PLe [ EVar "$z", EPrim PAdd [ a, rExpr ] ]) (EBool True)) zEq monoIdx) b5)
                                                    |> Result.andThen
                                                        (\( rLeSum, b6 ) ->
                                                            emitChecked (NAndIntro rIdx rLeSum) b6
                                                                |> Result.andThen (\( conj, b7 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt 0) rExpr (EPrim PAdd [ a, rExpr ]))) b7 |> Result.andThen (\( tr, b8 ) -> emitChecked (NModusPonens tr conj) b8))
                                                                |> Result.map (\( finIdx, b9 ) -> ( finIdx, EPrim PAdd [ a, rExpr ], b9 ))
                                                        )
                                            )
                                )
                    )


proveAtomNonNeg : ProofCtx -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveAtomNonNeg ctx atom b0 =
    let
        goal =
            FEq (EPrim PLe [ EInt 0, atom ]) (EBool True)
    in
    case findHyp goal ctx.hyps of
        Just idx ->
            Ok ( idx, b0 )

        Nothing ->
            case atom of
                EApp (EVar "List.length") listExpr ->
                    -- Prove `∀xs. 0 <= List.length xs == True` by genuine `NInduct "List"`!
                    proveListLengthNonNeg listExpr b0

                EInt n ->
                    if n >= 0 then
                        emitComputeEq 10 (EPrim PLe [ EInt 0, EInt n ]) (EBool True) b0

                    else
                        Err (Failure ("Negative literal " ++ String.fromInt n ++ " is not >= 0"))

                _ ->
                    proveLeByTransitivity ctx (EInt 0) atom b0


{-| Genuine zero-axiom proof by structural induction on `List` that `0 <= List.length xs == True`!
-}
proveListLengthNonNeg : Expr -> Builder -> Result ProofError ( Int, Builder )
proveListLengthNonNeg listExpr b0 =
    let
        varName =
            "$lenXs"

        body =
            FEq (EPrim PLe [ EInt 0, EApp (EVar "List.length") (EVar varName) ]) (EBool True)

        cacheKey =
            "$builtin_list_length_nonneg"

        getForAll bStart =
            case Dict.get cacheKey bStart.lemmaCache of
                Just idx ->
                    Ok ( idx, bStart )

                Nothing ->
                    -- Base: 0 <= List.length [] == True
                    let
                        baseLhs =
                            EPrim PLe [ EInt 0, EApp (EVar "List.length") (ECtor "[]" []) ]

                        tExpr =
                            EVar "$lenT"

                        lenT =
                            EApp (EVar "List.length") tExpr

                        lenCons =
                            EApp (EVar "List.length") (ECtor "::" [ EVar "$lenH", tExpr ])

                        ihFormula =
                            FEq (EPrim PLe [ EInt 0, lenT ]) (EBool True)
                    in
                    emitComputeEq 20 baseLhs (EBool True) bStart
                        |> Result.andThen
                            (\( baseIdx, b1 ) ->
                                emitChecked (NAssume ihFormula) b1
                                    |> Result.andThen
                                        (\( ihIdx, b2 ) ->
                                            -- 0 <= lenT  ==>  0 + 1 <= lenT + 1
                                            emitChecked (NIntAxiom (AxLeAddMono (EInt 0) lenT (EInt 1))) b2
                                                |> Result.andThen (\( axM, b3 ) -> emitChecked (NModusPonens axM ihIdx) b3)
                                                |> Result.andThen
                                                    (\( s1, b4 ) ->
                                                        -- 0 + 1 == 1
                                                        emitComputeEq 10 (EPrim PAdd [ EInt 0, EInt 1 ]) (EInt 1) b4
                                                            |> Result.andThen (\( z1, b5 ) -> emitChecked (NSubst "$x" (FEq (EPrim PLe [ EVar "$x", EPrim PAdd [ lenT, EInt 1 ] ]) (EBool True)) z1 s1) b5)
                                                            |> Result.andThen
                                                                (\( oneLe, b6 ) ->
                                                                    -- 0 <= 1 /\ 1 <= lenT + 1  ==>  0 <= lenT + 1
                                                                    emitComputeEq 10 (EPrim PLe [ EInt 0, EInt 1 ]) (EBool True) b6
                                                                        |> Result.andThen (\( zLe1, b7 ) -> emitChecked (NAndIntro zLe1 oneLe) b7)
                                                                        |> Result.andThen (\( conj, b8 ) -> emitChecked (NIntAxiom (AxLeTrans (EInt 0) (EInt 1) (EPrim PAdd [ lenT, EInt 1 ]))) b8 |> Result.andThen (\( tr, b9 ) -> emitChecked (NModusPonens tr conj) b9))
                                                                        |> Result.andThen
                                                                            (\( zeroLeT1, b10 ) ->
                                                                                -- lenT + 1 == 1 + lenT == List.length (h :: t)
                                                                                emitChecked (NIntAxiom (AxAddComm lenT (EInt 1))) b10
                                                                                    |> Result.andThen
                                                                                        (\( commIdx, b11 ) ->
                                                                                            emitComputeEq 20 (EPrim PAdd [ EInt 1, lenT ]) lenCons b11
                                                                                                |> Result.andThen (\( stepCons, b12 ) -> emitChecked (NTrans commIdx stepCons) b12)
                                                                                                |> Result.andThen (\( eqFin, b13 ) -> emitChecked (NSubst "$r" (FEq (EPrim PLe [ EInt 0, EVar "$r" ]) (EBool True)) eqFin zeroLeT1) b13)
                                                                                                |> Result.andThen
                                                                                                    (\( stepIdx, b14 ) ->
                                                                                                        emitChecked
                                                                                                            (NInduct "List" varName body [ ( "[]", [] ), ( "::", [ "$lenH", "$lenT" ] ) ] [ baseIdx, stepIdx ])
                                                                                                            b14
                                                                                                            |> Result.map (\( faIdx, b15 ) -> ( faIdx, { b15 | lemmaCache = Dict.insert cacheKey faIdx b15.lemmaCache } ))
                                                                                                    )
                                                                                        )
                                                                            )
                                                                )
                                                    )
                                        )
                            )
    in
    getForAll b0
        |> Result.andThen
            (\( faIdx, b1 ) ->
                if Elm.isValue b1.prog listExpr then
                    emitChecked (NForAllElim listExpr faIdx) b1

                else
                    let
                        ( fuel, val ) =
                            reduceToValue b1.prog 200 listExpr
                    in
                    if Elm.isValue b1.prog val then
                        emitChecked (NForAllElim val faIdx) b1
                            |> Result.andThen
                                (\( instIdx, b2 ) ->
                                    emitChecked (NCompute 0 fuel val listExpr) b2
                                        |> Result.andThen
                                            (\( eqIdx, b3 ) ->
                                                emitChecked (NSubst "$l" (FEq (EPrim PLe [ EInt 0, EApp (EVar "List.length") (EVar "$l") ]) (EBool True)) eqIdx instIdx) b3
                                            )
                                )

                    else
                        Err (Failure ("Cannot instantiate List.length non-negativity on non-value: " ++ Elm.exprToString listExpr))
            )


expandHypFacts : ProofCtx -> Builder -> Result ProofError ( List ( Formula, Int ), Builder )
expandHypFacts ctx b0 =
    let
        go hyps acc bAcc =
            case hyps of
                [] ->
                    Ok ( acc, bAcc )

                ( FEq (EPrim PLe [ x, y ]) (EBool False), idx ) :: rest ->
                    -- `x <= y == False` ==> `y < x == True` ==> `y + 1 <= x == True` and `y <= x == True`
                    emitChecked (NIntAxiom (AxNotLeToGt x y)) bAcc
                        |> Result.andThen (\( ax1, b1 ) -> emitChecked (NModusPonens ax1 idx) b1)
                        |> Result.andThen
                            (\( ltIdx, b2 ) ->
                                emitChecked (NIntAxiom (AxLtToLeSucc y x)) b2
                                    |> Result.andThen (\( ax2, b3 ) -> emitChecked (NModusPonens ax2 ltIdx) b3)
                                    |> Result.andThen
                                        (\( leSuccIdx, b4 ) ->
                                            emitChecked (NIntAxiom (AxLtToLe y x)) b4
                                                |> Result.andThen (\( ax3, b5 ) -> emitChecked (NModusPonens ax3 ltIdx) b5)
                                                |> Result.andThen
                                                    (\( leIdx, b6 ) ->
                                                        let
                                                            newFacts =
                                                                [ ( FEq (EPrim PLt [ y, x ]) (EBool True), ltIdx )
                                                                , ( FEq (EPrim PLe [ EPrim PAdd [ y, EInt 1 ], x ]) (EBool True), leSuccIdx )
                                                                , ( FEq (EPrim PLe [ y, x ]) (EBool True), leIdx )
                                                                ]
                                                        in
                                                        go rest (newFacts ++ acc) b6
                                                    )
                                        )
                            )

                ( FEq (EPrim PLt [ x, y ]) (EBool False), idx ) :: rest ->
                    emitChecked (NIntAxiom (AxNotLtToLe x y)) bAcc
                        |> Result.andThen (\( ax1, b1 ) -> emitChecked (NModusPonens ax1 idx) b1)
                        |> Result.andThen
                            (\( leIdx, b2 ) ->
                                go rest (( FEq (EPrim PLe [ y, x ]) (EBool True), leIdx ) :: acc) b2
                            )

                ( FEq (EPrim PLt [ x, y ]) (EBool True), idx ) :: rest ->
                    emitChecked (NIntAxiom (AxLtToLeSucc x y)) bAcc
                        |> Result.andThen (\( ax1, b1 ) -> emitChecked (NModusPonens ax1 idx) b1)
                        |> Result.andThen
                            (\( leSuccIdx, b2 ) ->
                                emitChecked (NIntAxiom (AxLtToLe x y)) b2
                                    |> Result.andThen (\( ax2, b3 ) -> emitChecked (NModusPonens ax2 idx) b3)
                                    |> Result.andThen
                                        (\( leIdx, b4 ) ->
                                            let
                                                newFacts =
                                                    [ ( FEq (EPrim PLe [ EPrim PAdd [ x, EInt 1 ], y ]) (EBool True), leSuccIdx )
                                                    , ( FEq (EPrim PLe [ x, y ]) (EBool True), leIdx )
                                                    ]
                                            in
                                            go rest (newFacts ++ acc) b4
                                        )
                            )

                ( FEq (EPrim PGe [ x, y ]) (EBool True), idx ) :: rest ->
                    emitChecked (NIntAxiom (AxGeToLe x y)) bAcc
                        |> Result.andThen (\( ax, b1 ) -> emitChecked (NSym ax) b1)
                        |> Result.andThen (\( sym, b2 ) -> emitChecked (NTrans sym idx) b2)
                        |> Result.andThen (\( leIdx, b3 ) -> go rest (( FEq (EPrim PLe [ y, x ]) (EBool True), leIdx ) :: acc) b3)

                ( FEq (EPrim PGt [ x, y ]) (EBool True), idx ) :: rest ->
                    emitChecked (NIntAxiom (AxGtToLt x y)) bAcc
                        |> Result.andThen (\( ax, b1 ) -> emitChecked (NSym ax) b1)
                        |> Result.andThen (\( sym, b2 ) -> emitChecked (NTrans sym idx) b2)
                        |> Result.andThen (\( ltIdx, b3 ) -> go (( FEq (EPrim PLt [ y, x ]) (EBool True), ltIdx ) :: rest) (( FEq (EPrim PLt [ y, x ]) (EBool True), ltIdx ) :: acc) b3)

                _ :: rest ->
                    go rest acc bAcc
    in
    go ctx.hyps [] b0


proveLeByTransitivity : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveLeByTransitivity ctx start target b0 =
    let
        edges =
            List.filterMap
                (\( f, idx ) ->
                    case f of
                        FEq (EPrim PLe [ x, y ]) (EBool True) ->
                            Just ( x, y, idx )

                        _ ->
                            Nothing
                )
                ctx.hyps

        -- BFS up to depth 5 over `<=` edges
        bfs queue visited =
            case queue of
                [] ->
                    Nothing

                ( cur, path ) :: rest ->
                    if cur == target then
                        Just (List.reverse path)

                    else if List.length path >= 5 then
                        bfs rest visited

                    else
                        let
                            nextSteps =
                                List.filterMap
                                    (\( x, y, idx ) ->
                                        if x == cur && not (List.member y visited) then
                                            Just ( y, ( x, y, idx ) :: path )

                                        else
                                            Nothing
                                    )
                                    edges
                        in
                        bfs (rest ++ nextSteps) (cur :: visited)
    in
    case bfs [ ( start, [] ) ] [] of
        Nothing ->
            Err (Failure ("omega could not prove: " ++ Elm.exprToString start ++ " <= " ++ Elm.exprToString target))

        Just [] ->
            emitChecked (NIntAxiom (AxLeRefl start)) b0

        Just (( _, _, firstIdx ) :: restPath) ->
            let
                chain curY curIdx remaining bAcc =
                    case remaining of
                        [] ->
                            Ok ( curIdx, bAcc )

                        ( _, nextY, edgeIdx ) :: more ->
                            emitChecked (NAndIntro curIdx edgeIdx) bAcc
                                |> Result.andThen (\( conj, b1 ) -> emitChecked (NIntAxiom (AxLeTrans start curY nextY)) b1 |> Result.andThen (\( tr, b2 ) -> emitChecked (NModusPonens tr conj) b2))
                                |> Result.andThen (\( combined, b3 ) -> chain nextY combined more b3)
            in
            let
                firstY =
                    case Array.get firstIdx b0.facts |> Maybe.map .conclusion of
                        Just (FEq (EPrim PLe [ _, y ]) _) ->
                            y

                        _ ->
                            target
            in
            chain firstY firstIdx restPath b0


rewriteExprWithEqHyps : List ( Formula, Int ) -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
rewriteExprWithEqHyps hyps startExpr b0 =
    let
        go remaining curExpr curEqIdx bAcc =
            case remaining of
                [] ->
                    Ok ( curEqIdx, curExpr, bAcc )

                ( FEq (EVar v) rhs, hIdx ) :: rest ->
                    if Set.member v (Elm.freeVars curExpr) && not (Set.member v (Elm.freeVars rhs)) then
                        let
                            nextExpr =
                                Elm.subst v rhs curExpr

                            tmpl =
                                FEq startExpr (Elm.subst v (EVar "$e") curExpr)
                        in
                        emitChecked (NSubst "$e" tmpl hIdx curEqIdx) bAcc
                            |> Result.andThen (\( nextEqIdx, b1 ) -> go rest nextExpr nextEqIdx b1)

                    else
                        go rest curExpr curEqIdx bAcc

                _ :: rest ->
                    go rest curExpr curEqIdx bAcc
    in
    emitChecked (NRefl startExpr) b0
        |> Result.andThen (\( reflIdx, b1 ) -> go hyps startExpr reflIdx b1)


{-| Canonical certified normalizer for integer sums & subtractions:
returns `(eqIdx, normExpr, bNext)` where `eqIdx` proves `FEq expr normExpr`
using ONLY `AxAddZeroRight`, `AxAddZeroLeft`, `AxAddComm`, `AxAddAssoc`,
`AxSubAdd`, `AxAddSub`, `AxSubSelf`, `NCompute`, `NTrans`, `NSubst`.
-}
emitNormalizeLinear : Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitNormalizeLinear expr b0 =
    case expr of
        EPrim PAdd [ EPrim PSub [ x, y ], z ] ->
            if y == z then
                -- `(x - y) + y == x` directly via AxSubAdd!
                emitChecked (NIntAxiom (AxSubAdd x y)) b0
                    |> Result.andThen
                        (\( axIdx, b1 ) ->
                            emitNormalizeLinear x b1
                                |> Result.andThen (\( xEq, xNorm, b2 ) -> emitChecked (NTrans axIdx xEq) b2 |> Result.map (\( t, b3 ) -> ( t, xNorm, b3 )))
                        )

            else
                emitNormalizeAdd (EPrim PSub [ x, y ]) z b0

        EPrim PAdd [ a, b ] ->
            emitNormalizeAdd a b b0

        EPrim PSub [ a, b ] ->
            if a == b then
                emitChecked (NIntAxiom (AxSubSelf a)) b0
                    |> Result.map (\( idx, b1 ) -> ( idx, EInt 0, b1 ))

            else
                emitChecked (NRefl expr) b0 |> Result.map (\( idx, b1 ) -> ( idx, expr, b1 ))

        _ ->
            emitChecked (NRefl expr) b0 |> Result.map (\( idx, b1 ) -> ( idx, expr, b1 ))


emitNormalizeAdd : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitNormalizeAdd a b b0 =
    emitNormalizeLinear a b0
        |> Result.andThen
            (\( eqA, na, b1 ) ->
                emitNormalizeLinear b b1
                    |> Result.andThen
                        (\( eqB, nb, b2 ) ->
                            emitCongAdd eqA eqB a na b nb b2
                                |> Result.andThen
                                    (\( congIdx, b3 ) ->
                                        emitMergeNormalizedSums na nb b3
                                            |> Result.andThen
                                                (\( mergeIdx, resExpr, b4 ) ->
                                                    emitChecked (NTrans congIdx mergeIdx) b4
                                                        |> Result.map (\( finIdx, b5 ) -> ( finIdx, resExpr, b5 ))
                                                )
                                    )
                        )
            )


emitCongAdd : Int -> Int -> Expr -> Expr -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitCongAdd eqA eqB a na b nb b0 =
    emitChecked (NRefl (EPrim PAdd [ a, b ])) b0
        |> Result.andThen
            (\( r0, b1 ) ->
                emitChecked (NSubst "$a" (FEq (EPrim PAdd [ a, b ]) (EPrim PAdd [ EVar "$a", b ])) eqA r0) b1
                    |> Result.andThen
                        (\( s1, b2 ) ->
                            emitChecked (NSubst "$b" (FEq (EPrim PAdd [ a, b ]) (EPrim PAdd [ na, EVar "$b" ])) eqB s1) b2
                        )
            )


{-| Merge two already-normalized right-associated sorted sums `s1 + s2` into one
canonical sorted right-associated sum with trailing constant (if non-zero),
emitting a certified equality proof `s1 + s2 == merged`.
-}
emitMergeNormalizedSums : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitMergeNormalizedSums s1 s2 b0 =
    case ( s1, s2 ) of
        ( EInt 0, _ ) ->
            emitChecked (NIntAxiom (AxAddZeroLeft s2)) b0
                |> Result.map (\( idx, b1 ) -> ( idx, s2, b1 ))

        ( _, EInt 0 ) ->
            emitChecked (NIntAxiom (AxAddZeroRight s1)) b0
                |> Result.map (\( idx, b1 ) -> ( idx, s1, b1 ))

        ( EInt m, EInt n ) ->
            emitComputeEq 5 (EPrim PAdd [ EInt m, EInt n ]) (EInt (m + n)) b0
                |> Result.map (\( idx, b1 ) -> ( idx, EInt (m + n), b1 ))

        ( EPrim PAdd [ h, t ], _ ) ->
            -- `(h + t) + s2 == h + (t + s2)` via AxAddAssoc, then merge `t + s2`, then insert `h`!
            emitChecked (NIntAxiom (AxAddAssoc h t s2)) b0
                |> Result.andThen
                    (\( assocIdx, b1 ) ->
                        emitMergeNormalizedSums t s2 b1
                            |> Result.andThen
                                (\( restEq, restNorm, b2 ) ->
                                    emitChecked (NRefl h) b2
                                        |> Result.andThen (\( rh, b3 ) -> emitCongAdd rh restEq h h (EPrim PAdd [ t, s2 ]) restNorm b3)
                                        |> Result.andThen (\( step1, b4 ) -> emitChecked (NTrans assocIdx step1) b4)
                                        |> Result.andThen
                                            (\( step2, b5 ) ->
                                                emitInsertNormalized h restNorm b5
                                                    |> Result.andThen (\( insEq, finExpr, b6 ) -> emitChecked (NTrans step2 insEq) b6 |> Result.map (\( fin, b7 ) -> ( fin, finExpr, b7 )))
                                            )
                                )
                    )

        _ ->
            emitInsertNormalized s1 s2 b0


emitInsertNormalized : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitInsertNormalized elem target b0 =
    case ( elem, target ) of
        ( EInt 0, _ ) ->
            emitChecked (NIntAxiom (AxAddZeroLeft target)) b0 |> Result.map (\( i, b1 ) -> ( i, target, b1 ))

        ( _, EInt 0 ) ->
            emitChecked (NIntAxiom (AxAddZeroRight elem)) b0 |> Result.map (\( i, b1 ) -> ( i, elem, b1 ))

        ( EInt m, EInt n ) ->
            emitComputeEq 5 (EPrim PAdd [ EInt m, EInt n ]) (EInt (m + n)) b0 |> Result.map (\( i, b1 ) -> ( i, EInt (m + n), b1 ))

        ( EPrim PSub [ x, EInt k ], EInt m ) ->
            if k == m then
                emitChecked (NIntAxiom (AxSubAdd x (EInt k))) b0 |> Result.map (\( i, b1 ) -> ( i, x, b1 ))

            else
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ elem, target ], b1 ))

        ( EInt m, EPrim PSub [ x, EInt k ] ) ->
            if k == m then
                emitChecked (NIntAxiom (AxAddComm (EInt m) (EPrim PSub [ x, EInt k ]))) b0
                    |> Result.andThen (\( cIdx, b1 ) -> emitChecked (NIntAxiom (AxSubAdd x (EInt k))) b1 |> Result.andThen (\( sIdx, b2 ) -> emitChecked (NTrans cIdx sIdx) b2))
                    |> Result.map (\( i, b3 ) -> ( i, x, b3 ))

            else
                emitChecked (NIntAxiom (AxAddComm elem target)) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ target, elem ], b1 ))

        ( _, EPrim PAdd [ h, t ] ) ->
            if compareAtom elem h /= GT then
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ elem, target ], b1 ))

            else
                -- `elem + (h + t) == (elem + h) + t == (h + elem) + t == h + (elem + t)`
                emitChecked (NIntAxiom (AxAddAssoc elem h t)) b0
                    |> Result.andThen (\( a1, b1 ) -> emitChecked (NSym a1) b1)
                    |> Result.andThen
                        (\( revAssoc, b2 ) ->
                            emitChecked (NIntAxiom (AxAddComm elem h)) b2
                                |> Result.andThen (\( comm, b3 ) -> emitChecked (NRefl t) b3 |> Result.andThen (\( rt, b4 ) -> emitCongAdd comm rt (EPrim PAdd [ elem, h ]) (EPrim PAdd [ h, elem ]) t t b4))
                                |> Result.andThen (\( s1, b5 ) -> emitChecked (NTrans revAssoc s1) b5)
                                |> Result.andThen
                                    (\( s2, b6 ) ->
                                        emitChecked (NIntAxiom (AxAddAssoc h elem t)) b6
                                            |> Result.andThen (\( a2, b7 ) -> emitChecked (NTrans s2 a2) b7)
                                            |> Result.andThen
                                                (\( swapped, b8 ) ->
                                                    emitInsertNormalized elem t b8
                                                        |> Result.andThen
                                                            (\( recEq, recExpr, b9 ) ->
                                                                emitChecked (NRefl h) b9
                                                                    |> Result.andThen (\( rh, b10 ) -> emitCongAdd rh recEq h h (EPrim PAdd [ elem, t ]) recExpr b10)
                                                                    |> Result.andThen (\( finStep, b11 ) -> emitChecked (NTrans swapped finStep) b11)
                                                                    |> Result.map (\( fin, b12 ) -> ( fin, EPrim PAdd [ h, recExpr ], b12 ))
                                                            )
                                                )
                                    )
                        )

        _ ->
            if compareAtom elem target == GT then
                emitChecked (NIntAxiom (AxAddComm elem target)) b0
                    |> Result.map (\( idx, b1 ) -> ( idx, EPrim PAdd [ target, elem ], b1 ))

            else
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0
                    |> Result.map (\( idx, b1 ) -> ( idx, EPrim PAdd [ elem, target ], b1 ))


compareAtom : Expr -> Expr -> Order
compareAtom a b =
    -- Put integer constants LAST (`GT` than any symbolic atom), sort symbolic atoms lexicographically!
    case ( a, b ) of
        ( EInt m, EInt n ) ->
            compare m n

        ( EInt _, _ ) ->
            GT

        ( _, EInt _ ) ->
            LT

        _ ->
            compare (Elm.exprToString a) (Elm.exprToString b)


splitLinearSum : Expr -> ( List Expr, Int )
splitLinearSum expr =
    case expr of
        EInt n ->
            ( [], n )

        EPrim PAdd [ h, t ] ->
            let
                ( ts, c ) =
                    splitLinearSum t
            in
            case h of
                EInt m ->
                    ( ts, m + c )

                _ ->
                    ( h :: ts, c )

        _ ->
            ( [ expr ], 0 )


emitLinearEq : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitLinearEq _ a b b0 =
    if a == b then
        emitChecked (NRefl a) b0

    else
        let
            ( fa, aRed ) =
                reduceToNormal b0.prog 200 a

            ( fb, bRed ) =
                reduceToNormal b0.prog 200 b
        in
        emitChecked (NCompute fa 0 a aRed) b0
            |> Result.andThen
                (\( redAIdx, b1 ) ->
                    emitChecked (NCompute fb 0 b bRed) b1
                        |> Result.andThen
                            (\( redBIdx, b2 ) ->
                                emitNormalizeLinear aRed b2
                                    |> Result.andThen
                                        (\( eqA, na, b3 ) ->
                                            emitNormalizeLinear bRed b3
                                                |> Result.andThen
                                                    (\( eqB, nb, b4 ) ->
                                                        if na == nb then
                                                            emitChecked (NTrans redAIdx eqA) b4
                                                                |> Result.andThen
                                                                    (\( aToN, b5 ) ->
                                                                        emitChecked (NTrans redBIdx eqB) b5
                                                                            |> Result.andThen (\( bToN, b6 ) -> emitChecked (NSym bToN) b6)
                                                                            |> Result.andThen (\( nToB, b7 ) -> emitChecked (NTrans aToN nToB) b7)
                                                                    )

                                                        else
                                                            Err (Failure ("Linear normal forms differ: " ++ Elm.exprToString na ++ " /= " ++ Elm.exprToString nb))
                                                    )
                                        )
                            )
                )



-- PASS 3: `requires` CALL-SITE CONTRACT CHECKING


type alias RequiresSpec =
    { modName : String
    , declName : String
    , targetFunc : String
    , paramNames : List String
    , predicate : Expr
    }


processRequires :
    { requireSpec : Bool }
    -> Program
    -> Dict String VerifiedLemma
    -> List ( String, LowerEnv, List Function )
    -> List RawProofDecl
    -> List ProofResult
processRequires opts prog lemmas _ proofDecls =
    let
        specs =
            List.filterMap (extractRequiresSpec prog) proofDecls

        specsByTarget =
            List.foldl (\sp acc -> Dict.insert sp.targetFunc sp acc) Dict.empty specs
    in
    List.concatMap (checkRequiresSpec opts prog lemmas specsByTarget) specs


extractRequiresSpec : Program -> RawProofDecl -> Maybe RequiresSpec
extractRequiresSpec prog decl =
    let
        impl =
            Node.value decl.func.declaration

        declName =
            Node.value impl.name
    in
    case matchProofCall decl.env "requires" (Node.value impl.expression) of
        Just [ condNode, callNode ] ->
            let
                envWithParams =
                    setLocals (Set.fromList decl.paramNames) decl.env

                ( condExpr, _ ) =
                    lowerExpr envWithParams condNode

                ( callExpr, _ ) =
                    lowerExpr envWithParams callNode

                ( headExpr, callArgs ) =
                    unrollApp callExpr
            in
            case headExpr of
                EVar targetFuncName ->
                    case Dict.get targetFuncName prog.funcs of
                        Just targetFunc ->
                            let
                                pairs =
                                    List.map2
                                        (\arg p ->
                                            case arg of
                                                EVar v ->
                                                    Just ( v, EVar p )

                                                _ ->
                                                    Nothing
                                        )
                                        callArgs
                                        targetFunc.params
                                        |> List.filterMap identity
                            in
                            Just
                                { modName = decl.modName
                                , declName = declName
                                , targetFunc = targetFuncName
                                , paramNames = targetFunc.params
                                , predicate = Elm.substMany pairs condExpr
                                }

                        Nothing ->
                            Nothing

                _ ->
                    Nothing

        _ ->
            Nothing


checkRequiresSpec :
    { requireSpec : Bool }
    -> Program
    -> Dict String VerifiedLemma
    -> Dict String RequiresSpec
    -> RequiresSpec
    -> List ProofResult
checkRequiresSpec opts prog lemmas specsByTarget spec =
    let
        appFuncs =
            Dict.toList prog.funcs
                |> List.filter (\( fname, _ ) -> not (Dict.member fname Elm.preludeProgram.funcs))

        obligations =
            List.concatMap
                (\( callerName, callerDecl ) ->
                    let
                        callerPrecond =
                            Dict.get callerName specsByTarget
                                |> Maybe.map (\sp -> [ FEq sp.predicate (EBool True) ])
                                |> Maybe.withDefault []

                        sites =
                            collectFunctionCallSites spec.targetFunc (List.length spec.paramNames) (Set.fromList callerDecl.params) [] callerPrecond callerDecl.body
                    in
                    List.map
                        (\( extraVars, conds, callArgs ) ->
                            let
                                predAtCall =
                                    Elm.substMany (List.map2 Tuple.pair spec.paramNames callArgs) spec.predicate

                                bodyF =
                                    List.foldr FImplies (FEq predAtCall (EBool True)) conds

                                fullF =
                                    List.foldr FForAll bodyF (callerDecl.params ++ extraVars)
                            in
                            ( callerName, fullF )
                        )
                        sites
                )
                appFuncs
    in
    if List.isEmpty obligations then
        [ { moduleName = spec.modName
          , name = spec.declName
          , kind = "requires"
          , goal = spec.targetFunc ++ " requires " ++ Elm.exprToString spec.predicate ++ " (0 app call sites)"
          , passed = True
          , specVerified = opts.requireSpec
          , certificate = Nothing
          , nodeCount = 0
          , specStepCount = 0
          , message = "Contract registered (no external call sites in app modules)"
          }
        ]

    else
        List.indexedMap
            (\idx ( callerName, goal ) ->
                let
                    ctx =
                        { prog = prog
                        , lemmas = lemmas
                        , hyps = []
                        , paramTypes = Dict.empty
                        , selfName = ""
                        , selfParams = []
                        , ihVar = Nothing
                        , ihFormula = Nothing
                        }

                    siteLabel =
                        spec.declName ++ " @ " ++ callerName ++ "#" ++ String.fromInt (idx + 1)
                in
                case runGoalProof prog goal (proveFormulaAuto 2 ctx goal) of
                    Err err ->
                        failResult spec.modName
                            siteLabel
                            "requires"
                            (Spec.formulaToString goal)
                            ("Caller `" ++ callerName ++ "` may violate `requires` precondition of `" ++ spec.targetFunc ++ "`: " ++ errorToString err)

                    Ok cert ->
                        if not (Check.accept prog goal cert) then
                            failResult spec.modName siteLabel "requires" (Spec.formulaToString goal) "Check.accept rejected requires certificate"

                        else if opts.requireSpec then
                            case Check.expandToSpec prog cert |> Maybe.andThen (\s -> Spec.replaySteps prog s |> Maybe.map (\t -> ( t, List.length s ))) of
                                Just ( thm, sCount ) ->
                                    if List.isEmpty (Spec.assumptionsOf thm) && Spec.conclusionOf thm == goal then
                                        { moduleName = spec.modName
                                        , name = siteLabel
                                        , kind = "requires"
                                        , goal = Spec.formulaToString goal
                                        , passed = True
                                        , specVerified = True
                                        , certificate = Just cert
                                        , nodeCount = List.length cert.nodes
                                        , specStepCount = sCount
                                        , message = "Call site in `" ++ callerName ++ "` verified by Check.accept + Spec.replaySteps"
                                        }

                                    else
                                        failResult spec.modName siteLabel "requires" (Spec.formulaToString goal) "Spec theorem mismatch"

                                Nothing ->
                                    failResult spec.modName siteLabel "requires" (Spec.formulaToString goal) "Spec.replaySteps failed"

                        else
                            { moduleName = spec.modName
                            , name = siteLabel
                            , kind = "requires"
                            , goal = Spec.formulaToString goal
                            , passed = True
                            , specVerified = False
                            , certificate = Just cert
                            , nodeCount = List.length cert.nodes
                            , specStepCount = 0
                            , message = "Call site in `" ++ callerName ++ "` verified by Check.accept"
                            }
            )
            obligations


collectFunctionCallSites :
    String
    -> Int
    -> Set String
    -> List String
    -> List Formula
    -> Expr
    -> List ( List String, List Formula, List Expr )
collectFunctionCallSites target arity avoid extraVars conds expr =
    let
        go =
            collectFunctionCallSites target arity avoid extraVars conds
    in
    case expr of
        ECtor _ args ->
            List.concatMap go args

        ERecord fields ->
            List.concatMap (\( _, v ) -> go v) fields

        EAccess r _ ->
            go r

        EUpdate r fields ->
            go r ++ List.concatMap (\( _, v ) -> go v) fields

        ELam x body ->
            collectFunctionCallSites target arity (Set.insert x avoid) (extraVars ++ [ x ]) conds body

        ELet x rhs body ->
            go rhs
                ++ collectFunctionCallSites target arity (Set.insert x avoid) (extraVars ++ [ x ]) (conds ++ [ FEq (EVar x) rhs ]) body

        EIf c t f ->
            go c
                ++ collectFunctionCallSites target arity avoid extraVars (conds ++ [ FEq c (EBool True) ]) t
                ++ collectFunctionCallSites target arity avoid extraVars (conds ++ [ FEq c (EBool False) ]) f

        ECase scrut arms ->
            go scrut
                ++ List.concatMap
                    (\( pat, body ) ->
                        let
                            ( patExpr, patVars ) =
                                lowerPatternToExpr pat
                        in
                        collectFunctionCallSites target
                            arity
                            (Set.union avoid (Set.fromList patVars))
                            (extraVars ++ patVars)
                            (conds ++ [ FEq scrut patExpr ])
                            body
                    )
                    arms

        EPrim PAnd [ a, b ] ->
            go a ++ collectFunctionCallSites target arity avoid extraVars (conds ++ [ FEq a (EBool True) ]) b

        EPrim POr [ a, b ] ->
            go a ++ collectFunctionCallSites target arity avoid extraVars (conds ++ [ FEq a (EBool False) ]) b

        EPrim _ args ->
            List.concatMap go args

        EApp _ _ ->
            let
                ( head, args ) =
                    unrollApp expr

                nested =
                    List.concatMap go args
            in
            case head of
                EVar fname ->
                    if fname == target && List.length args >= arity then
                        ( extraVars, conds, List.take arity args ) :: nested

                    else
                        nested

                _ ->
                    go head ++ nested

        _ ->
            []



-- BUILDER & LOW-LEVEL UTILITIES


emptyBuilder : Program -> Builder
emptyBuilder prog =
    { prog = prog
    , nodes = []
    , facts = Array.empty
    , lemmaCache = Dict.empty
    }


emptyCtx : Program -> ProofCtx
emptyCtx prog =
    { prog = prog
    , lemmas = Dict.empty
    , hyps = []
    , paramTypes = Dict.empty
    , selfName = ""
    , selfParams = []
    , ihVar = Nothing
    , ihFormula = Nothing
    }


runGoalProof : Program -> Formula -> (Builder -> Result ProofError ( Int, Builder )) -> Result ProofError Certificate
runGoalProof prog goal runner =
    runner (emptyBuilder prog)
        |> Result.map (\pair -> { goal = goal, nodes = List.reverse (Tuple.second pair).nodes })


emitChecked : CertNode -> Builder -> Result ProofError ( Int, Builder )
emitChecked node b =
    case Check.checkNode b.prog b.facts node of
        Nothing ->
            Err (Failure "Check.checkNode rejected emitted certificate node")

        Just fact ->
            let
                idx =
                    Array.length b.facts
            in
            Ok
                ( idx
                , { b
                    | nodes = node :: b.nodes
                    , facts = Array.push fact b.facts
                  }
                )


emitComputeEq : Int -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitComputeEq maxFuel lhs rhs b0 =
    if lhs == rhs then
        emitChecked (NRefl lhs) b0

    else
        let
            ( fuelL, lEnd ) =
                reduceToNormal b0.prog maxFuel lhs

            ( fuelR, rEnd ) =
                reduceToNormal b0.prog maxFuel rhs
        in
        if lEnd == rEnd then
            emitChecked (NCompute fuelL fuelR lhs rhs) b0

        else
            -- Also simplify any symbolic self-equalities `(x == x)` via certified `AxEqBoolRefl` + further reduction!
            case ( emitSimplifySelfEqs maxFuel lhs b0, True ) of
                ( Ok ( eqL, lFin, b1 ), _ ) ->
                    case emitSimplifySelfEqs maxFuel rhs b1 of
                        Ok ( eqR, rFin, b2 ) ->
                            if lFin == rFin then
                                emitChecked (NSym eqR) b2
                                    |> Result.andThen (\( symR, b3 ) -> emitChecked (NTrans eqL symR) b3)

                            else
                                Err
                                    (Failure
                                        ("Terms did not reduce to equal values within "
                                            ++ String.fromInt maxFuel
                                            ++ " steps: `"
                                            ++ Elm.exprToString lFin
                                            ++ "` /= `"
                                            ++ Elm.exprToString rFin
                                            ++ "`"
                                        )
                                    )

                        Err err ->
                            Err err

                ( Err err, _ ) ->
                    Err err


emitSimplifySelfEqs : Int -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitSimplifySelfEqs maxFuel startExpr b0 =
    emitSimplifySelfEqsStop Nothing maxFuel startExpr b0


emitSimplifySelfEqsStop : Maybe Expr -> Int -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitSimplifySelfEqsStop maybeStop maxFuel startExpr b0 =
    let
        stepReduce prog cur =
            case maybeStop of
                Just needle ->
                    reduceUntilContains prog maxFuel needle cur

                Nothing ->
                    reduceToNormal prog maxFuel cur

        hitStop e =
            case maybeStop of
                Just needle ->
                    containsExpr needle e

                Nothing ->
                    False

        go budget cur curEqIdx bAcc =
            let
                ( fuel, red ) =
                    stepReduce bAcc.prog cur
            in
            emitChecked (NCompute fuel 0 cur red) bAcc
                |> Result.andThen
                    (\( stepEq, b1 ) ->
                        emitChecked (NTrans curEqIdx stepEq) b1
                            |> Result.andThen
                                (\( accEq, b2 ) ->
                                    if budget <= 0 || hitStop red then
                                        Ok ( accEq, red, b2 )

                                    else
                                        case findSelfEqSubterm red of
                                            Just x ->
                                                let
                                                    target =
                                                        EPrim PEq [ x, x ]

                                                    nextRed =
                                                        replaceExprInExpr target (EBool True) red

                                                    tmpl =
                                                        FEq startExpr (replaceExprInExpr target (EVar "$eqr") red)
                                                in
                                                emitChecked (NIntAxiom (AxEqBoolRefl x)) b2
                                                    |> Result.andThen (\( axIdx, b3 ) -> emitChecked (NSubst "$eqr" tmpl axIdx accEq) b3)
                                                    |> Result.andThen (\( nextEq, b4 ) -> go (budget - 1) nextRed nextEq b4)

                                            Nothing ->
                                                case findAddSubSubterm red of
                                                    Just ( x, k ) ->
                                                        let
                                                            target =
                                                                EPrim PSub [ EPrim PAdd [ x, k ], k ]

                                                            nextRed =
                                                                replaceExprInExpr target x red

                                                            tmpl =
                                                                FEq startExpr (replaceExprInExpr target (EVar "$asub") red)
                                                        in
                                                        emitChecked (NIntAxiom (AxAddSub x k)) b2
                                                            |> Result.andThen (\( axIdx, b3 ) -> emitChecked (NSubst "$asub" tmpl axIdx accEq) b3)
                                                            |> Result.andThen (\( nextEq, b4 ) -> go (budget - 1) nextRed nextEq b4)

                                                    Nothing ->
                                                        Ok ( accEq, red, b2 )
                                )
                    )
    in
    emitChecked (NRefl startExpr) b0
        |> Result.andThen (\( r0, b1 ) -> go 24 startExpr r0 b1)


findSelfEqSubterm : Expr -> Maybe Expr
findSelfEqSubterm expr =
    case expr of
        EPrim PEq [ a, b ] ->
            if a == b then
                Just a

            else
                findSelfEqSubterm a |> maybeOrElse (\() -> findSelfEqSubterm b)

        ECtor _ args ->
            firstJust findSelfEqSubterm args

        ERecord fs ->
            firstJust (\( _, v ) -> findSelfEqSubterm v) fs

        EAccess r _ ->
            findSelfEqSubterm r

        EUpdate r fs ->
            findSelfEqSubterm r |> maybeOrElse (\() -> firstJust (\( _, v ) -> findSelfEqSubterm v) fs)

        ELam _ b ->
            findSelfEqSubterm b

        EApp f a ->
            findSelfEqSubterm f |> maybeOrElse (\() -> findSelfEqSubterm a)

        ELet _ rhs b ->
            findSelfEqSubterm rhs |> maybeOrElse (\() -> findSelfEqSubterm b)

        EIf c t f ->
            findSelfEqSubterm c |> maybeOrElse (\() -> findSelfEqSubterm t) |> maybeOrElse (\() -> findSelfEqSubterm f)

        ECase s arms ->
            findSelfEqSubterm s |> maybeOrElse (\() -> firstJust (\( _, b ) -> findSelfEqSubterm b) arms)

        EPrim _ args ->
            firstJust findSelfEqSubterm args

        _ ->
            Nothing


findAddSubSubterm : Expr -> Maybe ( Expr, Expr )
findAddSubSubterm expr =
    case expr of
        EPrim PSub [ EPrim PAdd [ x, k1 ], k2 ] ->
            if k1 == k2 then
                Just ( x, k1 )

            else
                findAddSubSubterm x |> maybeOrElse (\() -> findAddSubSubterm k1) |> maybeOrElse (\() -> findAddSubSubterm k2)

        ECtor _ args ->
            firstJust findAddSubSubterm args

        ERecord fs ->
            firstJust (\( _, v ) -> findAddSubSubterm v) fs

        EAccess r _ ->
            findAddSubSubterm r

        EUpdate r fs ->
            findAddSubSubterm r |> maybeOrElse (\() -> firstJust (\( _, v ) -> findAddSubSubterm v) fs)

        ELam _ b ->
            findAddSubSubterm b

        EApp f a ->
            findAddSubSubterm f |> maybeOrElse (\() -> findAddSubSubterm a)

        ELet _ rhs b ->
            findAddSubSubterm rhs |> maybeOrElse (\() -> findAddSubSubterm b)

        EIf c t f ->
            findAddSubSubterm c |> maybeOrElse (\() -> findAddSubSubterm t) |> maybeOrElse (\() -> findAddSubSubterm f)

        ECase s arms ->
            findAddSubSubterm s |> maybeOrElse (\() -> firstJust (\( _, b ) -> findAddSubSubterm b) arms)

        EPrim _ args ->
            firstJust findAddSubSubterm args

        _ ->
            Nothing


emitEvalChain : Int -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitEvalChain maxFuel start target b0 =
    if start == target then
        emitChecked (NEvalRefl start) b0

    else
        let
            go remaining cur curIdx bAcc =
                if cur == target then
                    Ok ( curIdx, bAcc )

                else if remaining <= 0 then
                    Err (Failure ("Evaluation did not reach `" ++ Elm.exprToString target ++ "` within fuel (stopped at `" ++ Elm.exprToString cur ++ "`)"))

                else
                    case Elm.stepRaw bAcc.prog cur of
                        Nothing ->
                            Err (Failure ("Evaluation got stuck at `" ++ Elm.exprToString cur ++ "` instead of `" ++ Elm.exprToString target ++ "`"))

                        Just next ->
                            emitChecked (NStepRaw cur) bAcc
                                |> Result.andThen (\( stepIdx, b1 ) -> emitChecked (NEvalTrans curIdx stepIdx) b1)
                                |> Result.andThen (\( nextIdx, b2 ) -> go (remaining - 1) next nextIdx b2)
        in
        emitChecked (NEvalRefl start) b0
            |> Result.andThen (\( r0, b1 ) -> go maxFuel start r0 b1)


reduceToNormal : Program -> Int -> Expr -> ( Int, Expr )
reduceToNormal prog maxFuel expr =
    let
        go used cur =
            if used >= maxFuel then
                ( used, cur )

            else
                case Elm.stepTotal prog cur of
                    Nothing ->
                        ( used, cur )

                    Just next ->
                        go (used + 1) next
    in
    go 0 expr


reduceToValue : Program -> Int -> Expr -> ( Int, Expr )
reduceToValue prog maxFuel expr =
    let
        go used cur =
            if Elm.isValue prog cur || used >= maxFuel then
                ( used, cur )

            else
                case Elm.stepTotal prog cur of
                    Nothing ->
                        ( used, cur )

                    Just next ->
                        go (used + 1) next
    in
    go 0 expr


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


containsExpr : Expr -> Expr -> Bool
containsExpr needle hay =
    if needle == hay then
        True

    else
        case hay of
            ECtor _ args ->
                List.any (containsExpr needle) args

            ERecord fs ->
                List.any (\( _, v ) -> containsExpr needle v) fs

            EAccess r _ ->
                containsExpr needle r

            EUpdate r fs ->
                containsExpr needle r || List.any (\( _, v ) -> containsExpr needle v) fs

            ELam _ b ->
                containsExpr needle b

            EApp f a ->
                containsExpr needle f || containsExpr needle a

            ELet _ rhs b ->
                containsExpr needle rhs || containsExpr needle b

            EIf c t f ->
                containsExpr needle c || containsExpr needle t || containsExpr needle f

            ECase s arms ->
                containsExpr needle s || List.any (\( _, b ) -> containsExpr needle b) arms

            EPrim _ args ->
                List.any (containsExpr needle) args

            _ ->
                False


containsExprInFormula : Expr -> Formula -> Bool
containsExprInFormula needle formula =
    case formula of
        FEq a b ->
            containsExpr needle a || containsExpr needle b

        FEval a b ->
            containsExpr needle a || containsExpr needle b

        FNot p ->
            containsExprInFormula needle p

        FAnd p q ->
            containsExprInFormula needle p || containsExprInFormula needle q

        FOr p q ->
            containsExprInFormula needle p || containsExprInFormula needle q

        FImplies p q ->
            containsExprInFormula needle p || containsExprInFormula needle q

        FForAll _ p ->
            containsExprInFormula needle p

        FExists _ p ->
            containsExprInFormula needle p

        _ ->
            False


replaceExprInExpr : Expr -> Expr -> Expr -> Expr
replaceExprInExpr needle rep expr =
    if expr == needle then
        rep

    else
        case expr of
            ECtor c args ->
                ECtor c (List.map (replaceExprInExpr needle rep) args)

            ERecord fs ->
                ERecord (List.map (\( k, v ) -> ( k, replaceExprInExpr needle rep v )) fs)

            EAccess r f ->
                EAccess (replaceExprInExpr needle rep r) f

            EUpdate r fs ->
                EUpdate (replaceExprInExpr needle rep r) (List.map (\( k, v ) -> ( k, replaceExprInExpr needle rep v )) fs)

            ELam x b ->
                ELam x (replaceExprInExpr needle rep b)

            EApp f a ->
                EApp (replaceExprInExpr needle rep f) (replaceExprInExpr needle rep a)

            ELet x rhs b ->
                ELet x (replaceExprInExpr needle rep rhs) (replaceExprInExpr needle rep b)

            EIf c t f ->
                EIf (replaceExprInExpr needle rep c) (replaceExprInExpr needle rep t) (replaceExprInExpr needle rep f)

            ECase s arms ->
                ECase (replaceExprInExpr needle rep s) (List.map (\( p, b ) -> ( p, replaceExprInExpr needle rep b )) arms)

            EPrim op args ->
                EPrim op (List.map (replaceExprInExpr needle rep) args)

            _ ->
                expr


replaceExprInFormula : Expr -> Expr -> Formula -> Formula
replaceExprInFormula needle rep formula =
    case formula of
        FTrue ->
            FTrue

        FFalse ->
            FFalse

        FEq a b ->
            FEq (replaceExprInExpr needle rep a) (replaceExprInExpr needle rep b)

        FEval a b ->
            FEval (replaceExprInExpr needle rep a) (replaceExprInExpr needle rep b)

        FNot p ->
            FNot (replaceExprInFormula needle rep p)

        FAnd p q ->
            FAnd (replaceExprInFormula needle rep p) (replaceExprInFormula needle rep q)

        FOr p q ->
            FOr (replaceExprInFormula needle rep p) (replaceExprInFormula needle rep q)

        FImplies p q ->
            FImplies (replaceExprInFormula needle rep p) (replaceExprInFormula needle rep q)

        FForAll x p ->
            FForAll x (replaceExprInFormula needle rep p)

        FExists x p ->
            FExists x (replaceExprInFormula needle rep p)


findHyp : Formula -> List ( Formula, Int ) -> Maybe Int
findHyp target hyps =
    case hyps of
        [] ->
            Nothing

        ( f, idx ) :: rest ->
            if f == target then
                Just idx

            else
                findHyp target rest


trySequence : List (() -> Result ProofError a) -> Result ProofError a
trySequence attempts =
    let
        go remaining lastErr =
            case remaining of
                [] ->
                    Err lastErr

                fn :: rest ->
                    case fn () of
                        Ok val ->
                            Ok val

                        Err (HoleError g hs) ->
                            Err (HoleError g hs)

                        Err err ->
                            go rest err
    in
    go attempts (Failure "All proof tactics failed")


tryFirstCandidate : (a -> Result ProofError b) -> List a -> ProofError -> Result ProofError b
tryFirstCandidate fn items defaultErr =
    case items of
        [] ->
            Err defaultErr

        x :: rest ->
            case fn x of
                Ok val ->
                    Ok val

                Err (HoleError g hs) ->
                    Err (HoleError g hs)

                Err _ ->
                    tryFirstCandidate fn rest defaultErr


failResult : String -> String -> String -> String -> String -> ProofResult
failResult modName name kind goal msg =
    { moduleName = modName
    , name = name
    , kind = kind
    , goal = goal
    , passed = False
    , specVerified = False
    , certificate = Nothing
    , nodeCount = 0
    , specStepCount = 0
    , message = msg
    }


errorToString : ProofError -> String
errorToString err =
    case err of
        Failure s ->
            s

        HoleError goal hyps ->
            let
                hypText =
                    if List.isEmpty hyps then
                        "  (none)"

                    else
                        String.join "\n" (List.map (\h -> "  - " ++ Spec.formulaToString h) hyps)
            in
            "Unfinished proof hole (`Proof.todo`):\nGoal:\n  "
                ++ Spec.formulaToString goal
                ++ "\nHypotheses:\n"
                ++ hypText


shortName : String -> String
shortName full =
    String.split "." full |> List.reverse |> List.head |> Maybe.withDefault full


freshIdent : Set String -> String -> String
freshIdent avoid base =
    let
        go n =
            let
                cand =
                    base ++ "_" ++ String.fromInt n
            in
            if Set.member cand avoid then
                go (n + 1)

            else
                cand
    in
    if Set.member base avoid then
        go 1

    else
        base


dedupStrings : List String -> List String
dedupStrings xs =
    List.foldr
        (\x acc ->
            if List.member x acc then
                acc

            else
                x :: acc
        )
        []
        xs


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


maybeOrElse : (() -> Maybe a) -> Maybe a -> Maybe a
maybeOrElse fallback m =
    case m of
        Just _ ->
            m

        Nothing ->
            fallback ()


firstJust : (a -> Maybe b) -> List a -> Maybe b
firstJust fn xs =
    case xs of
        [] ->
            Nothing

        x :: rest ->
            case fn x of
                Just y ->
                    Just y

                Nothing ->
                    firstJust fn rest
