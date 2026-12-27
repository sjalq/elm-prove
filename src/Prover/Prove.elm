module Prover.Prove exposing
    ( ProofResult
    , SourceFile
    , VerifyReport
    , parseAndLower
    , replayProject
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

The source frontend determines the requested statements. Every proof must
pass `Check.accept` and yield a closed, opaque `Spec.Theorem` through
primitive replay before it can be used by another declaration.

-}

import Array exposing (Array)
import Dict exposing (Dict)
import Elm.Parser
import Elm.Syntax.Declaration exposing (Declaration(..))
import Elm.Syntax.Expression as Syn exposing (Expression(..), Function, LetDeclaration(..))
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Module as SynModule
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.Pattern as SynPat
import Prover.Check as Check exposing (CertNode(..), Certificate, Fact)
import Prover.Elm as Elm exposing (Binder, CtorDecl, Expr(..), FuncDecl, Pattern(..), PrimOp(..), Program, Sort(..))
import Prover.Resolve as Resolve exposing (LowerEnv, ParsedModule)
import Prover.Self as Self
import Prover.Spec as Spec exposing (Formula(..), IntAxiom(..), Theorem)
import Prover.Typing as Typing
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


type alias VerifiedLemma =
    { name : String
    , formula : Formula
    , certificate : Certificate
    , origins : Origins
    }


type alias Origins =
    Dict Int ( String, Int )


type alias Draft =
    { certificate : Certificate, origins : Origins }


type alias Builder =
    { prog : Program
    , nodes : List CertNode
    , facts : Array Fact
    , lemmaCache : Dict String Int
    , imports : Dict ( String, Int ) Int
    , origins : Origins
    }


type RecursiveCall
    = At (List Expr) Int
    | InContainer String Formula


type alias ProofCtx =
    { prog : Program
    , lemmas : Dict String VerifiedLemma
    , hyps : List ( Formula, Int )
    , paramTypes : Typing.Context
    , selfName : String
    , selfParams : List String
    , recursive : List RecursiveCall
    , decided : Set String
    , witnessBudget : Int
    }


type alias RawProofDecl =
    { modName : String
    , env : LowerEnv
    , func : Function
    , paramNames : List String
    , paramTypes : Typing.Context
    }


type ProofError
    = HoleError Formula (List Formula)
    | Failure String


{-| Parse, lower, and verify all proof declarations, `terminatesBy` measures,
and `requires` call-site contracts across a set of `.elm` source files.
-}
verifyProject : { requireSpec : Bool } -> List SourceFile -> VerifyReport
verifyProject opts files =
    runProject { requireSpec = opts.requireSpec, mode = Generate } files


type Mode
    = Generate
    | Replay (Dict String Certificate)


type alias Options =
    { requireSpec : Bool, mode : Mode }


{-| Only source declarations define the statement and the set of obligations.
A replay never invokes proof search, even if a certificate is missing.
-}
replayProject : { requireSpec : Bool } -> List SourceFile -> List { name : String, certificate : Certificate } -> VerifyReport
replayProject opts files entries =
    let
        index =
            Dict.fromList (List.map (\entry -> ( entry.name, entry.certificate )) entries)

        report =
            runProject { requireSpec = opts.requireSpec, mode = Replay index } files

        expected =
            report.results
                |> List.filter (\r -> r.kind /= "registration")
                |> List.map (\r -> r.moduleName ++ "." ++ r.name)
                |> List.sort

        errors =
            if List.isEmpty entries then
                [ "No certificates supplied to replay" ]

            else if Dict.size index /= List.length entries then
                [ "Duplicate certificate names" ]

            else if Dict.keys index /= expected then
                [ "Certificate names do not cover the source obligations exactly" ]

            else
                []
    in
    { report | ok = report.ok && List.isEmpty errors, errors = report.errors ++ errors }
        |> (if opts.requireSpec && List.any (\r -> r.moduleName == "CheckProof") report.results && Dict.member "Prover.Check.accept" report.program.funcs then
                validateSelf

            else
                identity
           )


runProject : Options -> List SourceFile -> VerifyReport
runProject opts files =
    let
        parsed =
            parseAllFiles files
    in
    case parsed |> Result.andThen lowerAllModules of
        Err errs ->
            { ok = False
            , program = Elm.preludeProgram
            , results = Result.map (invalidDeclarations errs) parsed |> Result.withDefault []
            , errors = errs
            }

        Ok ( initialProg, proofDecls ) ->
            let
                ( progAfterMeasures, measureResults ) =
                    processMeasures opts initialProg proofDecls

                -- Pass 2: certifies theorem proofs in source order
                ( theoremResults, verifiedLemmas ) =
                    processTheorems opts progAfterMeasures proofDecls

                -- Pass 3: certifies `requires` call-site contracts across all app modules
                requiresResults =
                    processRequires opts progAfterMeasures verifiedLemmas proofDecls

                allResults =
                    measureResults ++ theoremResults ++ requiresResults

                allPassed =
                    not (List.isEmpty allResults) && List.all .passed allResults
            in
            { ok = allPassed
            , program = progAfterMeasures
            , results = allResults
            , errors =
                if List.isEmpty allResults then
                    [ "No proof declarations found" ]

                else
                    []
            }


{-| Self-verification entry point: runs `verifyProject { requireSpec = True }`
over the actual `Prover.Elm`, `Prover.Typing`, `Prover.Spec`, `Prover.Check`, `ElmProof`, and
`CheckProof` source files, and requires that `CheckProof.acceptSound` produces
a closed opaque `Spec.Theorem` tying `Prover.Check.accept` to `Prover.Spec.derives`.
-}
verifySelfCheck : List SourceFile -> VerifyReport
verifySelfCheck files =
    verifyProject { requireSpec = True } files |> validateSelf


validateSelf : VerifyReport -> VerifyReport
validateSelf report =
    let
        checked =
            List.filterMap
                (\r ->
                    if r.passed && r.specVerified then
                        Maybe.map (\cert -> ( r.moduleName ++ "." ++ r.name, cert.goal )) r.certificate

                    else
                        Nothing
                )
                report.results
                |> Dict.fromList

        require ( name, expected ) =
            if Dict.get name checked == Just expected then
                Nothing

            else
                Just ("Self-check requires the exact Spec-verified statement " ++ name)

        missing =
            List.filterMap require Self.requirements
    in
    { report | ok = report.ok && List.isEmpty missing, errors = report.errors ++ missing }


{-| Parse and lower app modules into a `Prover.Elm.Program` (used by `replay` and tests).
-}
parseAndLower : List SourceFile -> Result (List String) Program
parseAndLower files =
    parseAllFiles files
        |> Result.andThen lowerAllModules
        |> Result.map Tuple.first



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
                            in
                            go rest
                                ({ path = sf.path
                                 , name = modName
                                 , file = file
                                 , isProofLib = modName == "Proof"
                                 }
                                    :: acc
                                )
                                errs
    in
    if List.isEmpty files then
        Err [ "No Elm source files supplied" ]

    else
        go files [] [] |> Result.andThen Resolve.modules


{-| Source errors stop certification. Still associate malformed contracts
and measures with their declarations, including unresolved target modules.
-}
invalidDeclarations : List String -> List ParsedModule -> List ProofResult
invalidDeclarations errors modules =
    let
        index =
            Resolve.indexModules modules

        scan m =
            let
                env =
                    Resolve.environment m.name m.file.imports index

                classify (Node _ decl) =
                    case decl of
                        FunctionDeclaration fn ->
                            let
                                impl =
                                    Node.value fn.declaration

                                name =
                                    Node.value impl.name

                                prefix =
                                    m.name ++ "." ++ name ++ ":"

                                body =
                                    Node.value impl.expression

                                fail msg kind =
                                    Just (failResult m.name name kind "" msg)
                            in
                            case List.filter (String.startsWith prefix) errors |> List.head of
                                Nothing ->
                                    Nothing

                                Just error ->
                                    if matchProofCall env "requires" body /= Nothing then
                                        fail error "requires"

                                    else if matchProofCall env "terminatesBy" body /= Nothing then
                                        fail error "measure"

                                    else
                                        Nothing

                        _ ->
                            Nothing
            in
            List.filterMap classify m.file.declarations
    in
    List.concatMap scan modules


lowerAllModules : List ParsedModule -> Result (List String) ( Program, List RawProofDecl )
lowerAllModules parsed =
    let
        mods =
            List.filter (not << .isProofLib) parsed

        index =
            Resolve.indexModules mods

        declared =
            List.foldl (Resolve.declare index) Elm.preludeProgram mods

        lower m ( prog, envs ) =
            let
                env =
                    Resolve.environment m.name m.file.imports index

                next =
                    lowerAppModule env m.file prog
            in
            ( next, ( m, env ) :: envs )

        ( lowered, reversed ) =
            List.foldl lower ( declared, [] ) mods

        finish typed =
            let
                environments =
                    List.reverse reversed

                proofs =
                    List.concatMap
                        (\( m, env ) -> extractProofDecls m.name { env | program = typed } m.file)
                        environments

                withoutScripts =
                    List.foldl (\d -> Dict.remove d.env.owner) typed.funcs proofs

                program =
                    computeTotalityFixedPoint { typed | funcs = withoutScripts }
            in
            ( program, proofs )
    in
    case ( Resolve.issues index declared mods, checkDeclarations lowered ) of
        ( [], Ok typed ) ->
            Ok (finish typed)

        ( problems, Err errors ) ->
            Err (problems ++ errors)

        ( problems, _ ) ->
            Err problems


type Work
    = Visit String
    | Finish FuncDecl


{-| Postorder the call graph with an explicit stack. Remove a declaration
on entry, so a shared dependency is inspected once and a back edge cannot
restart the traversal. A cycle has no first admissible member. Its first
unresolved dependency will block admission when we visit the result.
-}
dependencyOrder : Dict String FuncDecl -> List FuncDecl
dependencyOrder declarations =
    let
        walk remaining stack reversed =
            case stack of
                [] ->
                    List.reverse reversed

                (Finish fn) :: rest ->
                    walk remaining rest (fn :: reversed)

                (Visit name) :: rest ->
                    case Dict.get name remaining of
                        Nothing ->
                            walk remaining rest reversed

                        Just fn ->
                            let
                                pending =
                                    Dict.remove name remaining

                                enqueue dependency tail =
                                    if Dict.member dependency pending then
                                        Visit dependency :: tail

                                    else
                                        tail
                            in
                            walk pending (Set.foldl enqueue (Finish fn :: rest) (Elm.freeVars fn.body)) reversed
    in
    walk declarations (List.map Visit (Dict.keys declarations)) []


{-| Infer unannotated declarations in dependency order. Only declared
identities are put into scope. An unresolved call cannot become a free
logical variable. Each body is checked against the completed signatures.
-}
checkDeclarations : Program -> Result (List String) Program
checkDeclarations prog =
    let
        userFunctions =
            Dict.diff prog.funcs Elm.preludeProgram.funcs

        pending =
            Dict.filter (\name _ -> not (Dict.member name prog.signatures)) userFunctions

        infer fn p =
            let
                placeholder =
                    List.foldr Typing.arrow (Generic "$return") (List.map (\x -> Generic ("$param:" ++ x)) fn.params)

                seeded =
                    { p | signatures = Dict.insert fn.name placeholder p.signatures }
            in
            case Typing.checkDeclaration seeded fn of
                Ok sort ->
                    { p | signatures = Dict.insert fn.name sort p.signatures }

                Err _ ->
                    seeded

        typed =
            List.foldl infer prog (dependencyOrder pending)

        errors =
            Dict.values userFunctions
                |> List.filterMap
                    (\fn ->
                        if Set.size (Set.fromList fn.params) /= List.length fn.params then
                            Just (fn.name ++ ": duplicate parameters")

                        else
                            case Typing.checkDeclaration typed fn of
                                Err msg ->
                                    Just msg

                                Ok inferred ->
                                    case Dict.get fn.name typed.signatures of
                                        Just declared ->
                                            if not (Typing.validate typed declared) then
                                                Just (fn.name ++ ": invalid or unsupported annotation " ++ Typing.describe declared)

                                            else if not (Typing.generalEnough typed inferred declared) then
                                                Just (fn.name ++ ": signature is more general than its implementation")

                                            else
                                                Nothing

                                        Nothing ->
                                            Just (fn.name ++ ": missing signature")
                    )
    in
    if List.isEmpty errors then
        Ok typed

    else
        Err errors


{-| In dependency order one pass suffices to reach the structural
fixed point, including following a new measured admission.
-}
computeTotalityFixedPoint : Program -> Program
computeTotalityFixedPoint initial =
    let
        admit fn prog =
            if Elm.recursionDescends prog fn && Elm.dependenciesTotal prog fn then
                Elm.addFunc { fn | isTotal = True } prog

            else
                prog
    in
    Dict.filter (\_ fn -> not fn.isTotal) initial.funcs
        |> dependencyOrder
        |> List.foldl admit initial


lowerAppModule : LowerEnv -> File -> Program -> Program
lowerAppModule baseEnv file prog =
    List.foldl
        (\(Node _ decl) pAcc ->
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
                            Elm.addFunc recDecl pAcc

                        Nothing ->
                            pAcc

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
                    p2

                _ ->
                    pAcc
        )
        prog
        file.declarations


lowerFuncImpl : LowerEnv -> String -> List (Node SynPat.Pattern) -> Node Expression -> ( List String, Expr, List FuncDecl )
lowerFuncImpl baseEnv owner argNodes bodyNode =
    let
        ( params, wrappers, locals ) =
            lowerArgPatterns baseEnv argNodes baseEnv.locals

        env1 =
            { baseEnv | owner = owner, locals = locals, lifted = [] }

        ( bodyExpr, env2 ) =
            lowerExpr env1 bodyNode

        wrappedBody =
            List.foldr (\wrap acc -> wrap acc) bodyExpr wrappers
    in
    ( params, wrappedBody, env2.lifted )


wrapPattern : String -> Pattern -> Expr -> Expr
wrapPattern name pat body =
    ECase (EVar name) [ ( pat, body ) ]


lowerArgPatterns : LowerEnv -> List (Node SynPat.Pattern) -> Set String -> ( List String, List (Expr -> Expr), Set String )
lowerArgPatterns env argNodes initLocals =
    let
        go idx nodes pAcc wAcc locAcc =
            case nodes of
                [] ->
                    ( List.reverse pAcc, List.reverse wAcc, locAcc )

                ((Node _ pat) as sourcePat) :: rest ->
                    case unwrapPat pat of
                        SynPat.VarPattern v ->
                            go (idx + 1) rest (v :: pAcc) wAcc (Set.insert v locAcc)

                        SynPat.AllPattern ->
                            let
                                pName =
                                    "$p" ++ Resolve.position sourcePat
                            in
                            go (idx + 1) rest (pName :: pAcc) wAcc (Set.insert pName locAcc)

                        other ->
                            let
                                pName =
                                    "$p" ++ Resolve.position sourcePat

                                loweredPat =
                                    lowerPattern env other

                                wrapper =
                                    wrapPattern pName loweredPat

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


lowerPattern : LowerEnv -> SynPat.Pattern -> Pattern
lowerPattern env pat =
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
            PCtor "$unsupported.float-pattern" []

        SynPat.VarPattern v ->
            PVar v

        SynPat.ParenthesizedPattern (Node _ inner) ->
            lowerPattern env inner

        SynPat.AsPattern (Node _ inner) (Node _ aliasName) ->
            PAs (lowerPattern env inner) aliasName

        SynPat.UnConsPattern (Node _ h) (Node _ t) ->
            PCtor "::" [ lowerPattern env h, lowerPattern env t ]

        SynPat.ListPattern items ->
            List.foldr (\(Node _ p) acc -> PCtor "::" [ lowerPattern env p, acc ]) (PCtor "[]" []) items

        SynPat.TuplePattern items ->
            case List.map (Node.value >> lowerPattern env) items of
                [ a, b ] ->
                    PCtor "Pair" [ a, b ]

                [ a, b, c ] ->
                    PCtor "Triple" [ a, b, c ]

                _ ->
                    PCtor "$unsupported.tuple-pattern" []

        SynPat.NamedPattern qref subPats ->
            case Resolve.value env qref.moduleName qref.name of
                "True" ->
                    PBool True

                "False" ->
                    PBool False

                full ->
                    PCtor full (List.map (Node.value >> lowerPattern env) subPats)

        SynPat.RecordPattern names ->
            PRecord (List.map (\(Node _ name) -> ( name, name )) names)


patternBoundVars : Pattern -> Set String
patternBoundVars =
    Elm.patternVars


lowerExpr : LowerEnv -> Node Expression -> ( Expr, LowerEnv )
lowerExpr env ((Node _ expr) as source) =
    case expr of
        UnitExpr ->
            ( EUnit, env )

        Integer n ->
            ( EInt n, env )

        Hex n ->
            ( EInt n, env )

        Floatable _ ->
            ( EGlobal ("$unsupported.Float literal at " ++ env.owner ++ ":" ++ Resolve.position source), env )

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
                    ( EGlobal "$unsupported.tuple", env2 )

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
                    lowerArgPatterns env lam.args env.locals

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
                            let
                                lp =
                                    lowerPattern eAcc pat

                                loc2 =
                                    Set.union (patternBoundVars lp) eAcc.locals

                                ( rhs, eAcc2 ) =
                                    lowerExpr { eAcc | locals = loc2 } rhsNode
                            in
                            ( ( lp, rhs ) :: accArms, { eAcc2 | locals = eAcc.locals } )
                        )
                        ( [], env1 )
                        cb.cases
            in
            ( ECase scrut (List.reverse arms), env2 )

        LetExpression lb ->
            lowerLet env lb.declarations lb.expression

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
                            case Resolve.constructor env1 modParts name of
                                Just ( cName, arity ) ->
                                    ( applyCtor cName arity args, env1 )

                                Nothing ->
                                    ( List.foldl (\a f -> EApp f a) (lowerName env1 modParts name) args, env1 )

                        _ ->
                            let
                                ( headExpr, env2 ) =
                                    lowerExpr env1 headNode
                            in
                            ( List.foldl (\a f -> EApp f a) headExpr args, env2 )

        GLSLExpression _ ->
            ( EGlobal ("$unsupported.GLSL at " ++ env.owner ++ ":" ++ Resolve.position source), env )


type alias Local =
    { pattern : Pattern, params : List String, body : Expr, position : String, signature : Maybe Sort }


{-| All let names are in scope in every RHS. Order strict bindings by
dependency, lifting recursive function groups with one shared environment.
The source position is stable when a claim is lowered a second time.
-}
lowerLet : LowerEnv -> List (Node LetDeclaration) -> Node Expression -> ( Expr, LowerEnv )
lowerLet env decls bodyNode =
    let
        bound (Node _ decl) =
            case decl of
                LetDestructuring (Node _ pat) _ ->
                    Elm.patternVars (lowerPattern env pat)

                LetFunction fn ->
                    Set.singleton (Node.value (Node.value fn.declaration).name)

        names =
            List.foldl (bound >> Set.union) Set.empty decls

        scoped =
            { env | locals = Set.union names env.locals }

        lower ((Node _ decl) as node) ( rev, acc ) =
            case decl of
                LetDestructuring (Node _ pat) rhs ->
                    let
                        ( value, next ) =
                            lowerExpr acc rhs
                    in
                    ( Local (lowerPattern env pat) [] value (Resolve.position node) Nothing :: rev, next )

                LetFunction fn ->
                    let
                        impl =
                            Node.value fn.declaration

                        ( params, wrappers, locals ) =
                            lowerArgPatterns acc impl.arguments acc.locals

                        ( value, next ) =
                            lowerExpr { acc | locals = locals } impl.expression

                        wrapped =
                            List.foldr (\transform result -> transform result) value wrappers
                    in
                    ( Local (PVar (Node.value impl.name)) params wrapped (Resolve.position impl.name) (Resolve.signature acc fn) :: rev
                    , { next | locals = acc.locals }
                    )

        ( bindings, afterRhs ) =
            List.foldl lower ( [], scoped ) decls

        ( body, afterBody ) =
            lowerExpr afterRhs bodyNode

        deps binding =
            Set.diff (Elm.freeVars binding.body) (Set.fromList binding.params)

        wrap binding expr =
            case binding.pattern of
                PVar name ->
                    ELet name binding.signature (List.foldr ELam binding.body binding.params) expr

                pattern ->
                    ECase binding.body [ ( pattern, expr ) ]

        order pending ordered lifted =
            case pending of
                [] ->
                    ( List.foldr wrap body (List.reverse ordered), { afterBody | locals = env.locals, lifted = lifted } )

                _ ->
                    let
                        left =
                            List.foldl (.pattern >> Elm.patternVars >> Set.union) Set.empty pending

                        ready binding =
                            Set.isEmpty (Set.intersect left (deps binding))

                        ( layer, rest ) =
                            List.partition ready pending
                    in
                    if not (List.isEmpty layer) then
                        order rest (List.reverse layer ++ ordered) lifted

                    else
                        let
                            functions =
                                List.filterMap
                                    (\binding ->
                                        case binding.pattern of
                                            PVar name ->
                                                if List.isEmpty binding.params then
                                                    Nothing

                                                else
                                                    Just ( name, binding )

                                            _ ->
                                                Nothing
                                    )
                                    pending

                            -- A recursive group can have strict consumers that
                            -- must run after its closures have been introduced.
                            -- Only lift functions closed over the group and
                            -- previously ordered bindings.
                            closedGroup candidates =
                                let
                                    namesInGroup =
                                        Set.fromList (List.map Tuple.first candidates)

                                    blocked =
                                        Set.diff left namesInGroup

                                    selected =
                                        List.filter (\( _, fn ) -> Set.isEmpty (Set.intersect blocked (deps fn))) candidates
                                in
                                if List.length selected == List.length candidates then
                                    selected

                                else
                                    closedGroup selected

                            funcs =
                                closedGroup functions

                            groupNames =
                                Set.fromList (List.map Tuple.first funcs)

                            consumers =
                                List.filter (\fn -> Set.isEmpty (Set.intersect groupNames (Elm.patternVars fn.pattern))) pending

                            captured =
                                List.foldl (Tuple.second >> deps >> Set.union) Set.empty funcs
                                    |> Set.intersect scoped.locals
                                    |> (\set -> Set.diff set left)
                                    |> Set.toList

                            liftedName name binding =
                                env.owner ++ ".$let_" ++ name ++ "_" ++ binding.position

                            replace ( name, binding ) =
                                ( name, List.foldl (\c f -> EApp f (EVar c)) (EGlobal (liftedName name binding)) captured )

                            replacements =
                                List.map replace funcs

                            lift ( name, binding ) =
                                { name = liftedName name binding
                                , params = captured ++ binding.params
                                , body = Elm.substMany replacements binding.body
                                , isTotal = False
                                }

                            closure ( _, binding ) ( name, reference ) =
                                Local (PVar name) [] reference binding.position binding.signature
                        in
                        if List.isEmpty funcs then
                            ( EGlobal ("$unsupported.recursive let value in " ++ env.owner), env )

                        else
                            order consumers (List.map2 closure funcs replacements ++ ordered) (List.map lift funcs ++ lifted)
    in
    if Set.size names /= List.sum (List.map (bound >> Set.size) decls) then
        ( EGlobal ("$duplicate.let binding in " ++ env.owner), env )

    else
        order (List.reverse bindings) [] afterBody.lifted


lowerSetters : LowerEnv -> List (Node Syn.RecordSetter) -> ( List ( String, Expr ), LowerEnv )
lowerSetters env setters =
    List.foldl
        (\(Node _ ( Node _ k, vNode )) ( acc, eAcc ) ->
            let
                ( v, eAcc2 ) =
                    lowerExpr eAcc vNode
            in
            ( ( k, v ) :: acc, eAcc2 )
        )
        ( [], env )
        setters
        |> Tuple.mapFirst List.reverse


lowerExprList : LowerEnv -> List (Node Expression) -> ( List Expr, LowerEnv )
lowerExprList env nodes =
    List.foldl
        (\n ( acc, eAcc ) ->
            let
                ( e, eAcc2 ) =
                    lowerExpr eAcc n
            in
            ( e :: acc, eAcc2 )
        )
        ( [], env )
        nodes
        |> Tuple.mapFirst List.reverse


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
            params =
                List.range 0 (arity - 1) |> List.map (\i -> "$c" ++ String.fromInt i)

            ctor =
                List.foldr ELam (ECtor name (List.map EVar params)) params
        in
        List.foldl (\a f -> EApp f a) ctor args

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
    if List.isEmpty modParts && (Set.member name env.locals || Dict.member name env.substitutions) then
        Dict.get name env.substitutions |> Maybe.withDefault (EVar name)

    else
        case Resolve.constructor env modParts name of
            Just ( ctor, arity ) ->
                applyCtor ctor arity []

            Nothing ->
                EGlobal (Resolve.value env modParts name)


lowerBinOp : String -> Expr -> Expr -> Expr
lowerBinOp op l r =
    case op of
        "|>" ->
            EApp r l

        "<|" ->
            EApp l r

        ">>" ->
            ELet "$l" Nothing l (ELet "$r" Nothing r (ELam "$x" (EApp (EVar "$r") (EApp (EVar "$l") (EVar "$x")))))

        "<<" ->
            ELet "$l" Nothing l (ELet "$r" Nothing r (ELam "$x" (EApp (EVar "$l") (EApp (EVar "$r") (EVar "$x")))))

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
            EApp (EApp (EGlobal ("$unsupported." ++ op)) l) r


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

                        owner =
                            modName ++ "." ++ Node.value impl.name

                        scheme =
                            Dict.get owner env.program.signatures |> Maybe.withDefault (Generic "_")

                        ( params, _, _ ) =
                            lowerArgPatterns env impl.arguments Set.empty

                        types =
                            List.map2 Tuple.pair params (Typing.arguments scheme) |> Dict.fromList
                    in
                    if Typing.result scheme == Typing.atom "Proof.Proof" then
                        Just
                            { modName = modName
                            , env = parameterEnv { env | owner = owner, bindings = types } params impl.arguments
                            , func = fn
                            , paramNames = params
                            , paramTypes = types
                            }

                    else
                        Nothing

                _ ->
                    Nothing
        )
        file.declarations


{-| A destructured argument remains ONE quantified value. Each bound
component is a projection of that value, including nested record patterns.
The typed declaration check requires irrefutable argument patterns.
-}
parameterEnv : LowerEnv -> List String -> List (Node SynPat.Pattern) -> LowerEnv
parameterEnv env names patterns =
    let
        project ( name, raw ) acc =
            case lowerPattern env (Node.value raw) of
                PVar _ ->
                    acc

                PWild ->
                    acc

                pat ->
                    Set.foldl (\x -> Dict.insert x (ECase (EVar name) [ ( pat, EVar x ) ])) acc (Elm.patternVars pat)
    in
    { env
        | locals = Set.union env.locals (Set.fromList names)
        , substitutions = List.foldl project env.substitutions (List.map2 Tuple.pair names patterns)
    }


unwrapExpr : Expression -> Expression
unwrapExpr expr =
    case expr of
        ParenthesizedExpression (Node _ inner) ->
            unwrapExpr inner

        _ ->
            expr



-- PASS 1: MEASURED TERMINATION (`terminatesBy`)


type alias Evidence =
    { result : ProofResult, cert : Certificate, theorem : Theorem, origins : Origins }


verifyObligation : Options -> Program -> String -> String -> String -> Formula -> (() -> Result ProofError Draft) -> Result String Evidence
verifyObligation opts prog modName name kind goal make =
    let
        candidate =
            case opts.mode of
                Generate ->
                    make () |> Result.mapError errorToString

                Replay entries ->
                    Dict.get (modName ++ "." ++ name) entries
                        |> Maybe.map (\cert -> Draft cert Dict.empty)
                        |> Result.fromMaybe "Missing certificate for source obligation"

        verified origins cert steps theorem =
            let
                checked =
                    opts.requireSpec || kind == "measure"
            in
            { result =
                { moduleName = modName
                , name = name
                , kind = kind
                , goal = Spec.formulaToString goal
                , passed = True
                , specVerified = checked
                , certificate = Just cert
                , nodeCount = List.length cert.nodes
                , specStepCount =
                    if checked then
                        List.length steps

                    else
                        0
                , message =
                    if checked then
                        "Verified by Check.accept + Spec.replaySteps"

                    else
                        "Verified by Check.accept"
                }
            , cert = cert
            , origins = origins
            , theorem = theorem
            }
    in
    candidate
        |> Result.andThen
            (\draft ->
                let
                    cert =
                        draft.certificate
                in
                if cert.goal /= goal then
                    Err "Certificate goal differs from source obligation"

                else if not (Check.accept prog goal cert) then
                    Err "Check.accept rejected certificate"

                else
                    Check.expandToSpec prog cert
                        |> Maybe.andThen
                            (\steps ->
                                Spec.replaySteps prog steps
                                    |> Maybe.andThen
                                        (\theorem ->
                                            if Spec.closed goal theorem then
                                                Just (verified draft.origins cert steps theorem)

                                            else
                                                Nothing
                                        )
                            )
                        |> Result.fromMaybe "Spec.replaySteps did not derive the closed source obligation"
            )


registration : String -> String -> String -> ProofResult
registration modName name description =
    { moduleName = modName
    , name = name
    , kind = "registration"
    , goal = description
    , passed = True
    , specVerified = False
    , certificate = Nothing
    , nodeCount = 0
    , specStepCount = 0
    , message = "Registered without proof obligations"
    }


type alias Target =
    { modName : String
    , declName : String
    , targetFunc : String
    , paramNames : List String
    , predicate : Expr
    }


{-| A declaration describes the entire domain of its target. Substituting
a permutation is valid, dropping arguments or identifying two is not.
-}
extractTarget : String -> Program -> RawProofDecl -> Maybe (Result ProofResult Target)
extractTarget combinator prog decl =
    let
        impl =
            Node.value decl.func.declaration

        name =
            Node.value impl.name

        env =
            setLocals (Set.fromList decl.paramNames) decl.env

        kind =
            if combinator == "requires" then
                "requires"

            else
                "measure"

        fail error =
            Err (failResult decl.modName name kind "" (combinator ++ ": " ++ error))

        extract callNode predicateNode =
            let
                ( call, _ ) =
                    lowerExpr env callNode

                ( predicate, _ ) =
                    lowerExpr env predicateNode

                ( head, args ) =
                    unrollApp call

                local arg =
                    case arg of
                        EVar x ->
                            Just x

                        _ ->
                            Nothing

                names =
                    List.filterMap local args
            in
            case head of
                EGlobal target ->
                    case Dict.get target prog.funcs of
                        Nothing ->
                            fail ("Unknown function " ++ target)

                        Just func ->
                            if List.isEmpty args || List.length func.params /= List.length args || List.length names /= List.length args || List.sort names /= List.sort decl.paramNames || Set.size (Set.fromList names) /= List.length names then
                                fail "Expected a saturated call using each declaration parameter exactly once"

                            else
                                let
                                    body =
                                        Elm.substMany (List.map2 (\x y -> ( x, EVar y )) names func.params) predicate

                                    expected =
                                        if kind == "measure" then
                                            Typing.int

                                        else
                                            Typing.bool
                                in
                                case Typing.check prog (Spec.functionParams prog func) body expected of
                                    Err msg ->
                                        fail msg

                                    Ok _ ->
                                        Ok { modName = decl.modName, declName = name, targetFunc = target, paramNames = func.params, predicate = body }

                _ ->
                    fail "Expected a direct call to an app function"
    in
    matchProofCall env combinator (Node.value impl.expression)
        |> Maybe.map
            (\args ->
                case args of
                    [ a, b ] ->
                        if combinator == "requires" then
                            extract b a

                        else
                            extract a b

                    _ ->
                        fail "Expected exactly two arguments"
            )


processMeasures : Options -> Program -> List RawProofDecl -> ( Program, List ProofResult )
processMeasures opts initial decls =
    let
        targets =
            List.filterMap (extractTarget "terminatesBy" initial) decls

        pass prog pending reversed =
            let
                attempt target ( current, deferred, acc ) =
                    case target of
                        Err failure ->
                            ( current, deferred, failure :: acc )

                        Ok spec ->
                            case verifyMeasure opts current spec of
                                Ok ( admitted, rows ) ->
                                    ( computeTotalityFixedPoint admitted, deferred, List.foldl (::) acc rows )

                                Err failure ->
                                    ( current, ( target, failure ) :: deferred, acc )

                ( next, retry, out ) =
                    List.foldl attempt ( prog, [], reversed ) pending
            in
            if List.isEmpty retry || List.length retry == List.length pending then
                ( next, List.reverse out ++ List.reverse (List.map Tuple.second retry) )

            else
                pass next (List.reverse (List.map Tuple.first retry)) out
    in
    pass initial targets []


verifyMeasure : Options -> Program -> Target -> Result ProofResult ( Program, List ProofResult )
verifyMeasure opts prog spec =
    let
        description =
            spec.targetFunc ++ " terminatesBy " ++ Elm.exprToString spec.predicate

        fail msg =
            failResult spec.modName spec.declName "measure" description msg

        ctx =
            emptyCtx prog

        prove count i goal =
            let
                name =
                    if count == 1 then
                        spec.declName

                    else
                        spec.declName ++ "#" ++ String.fromInt (i + 1)
            in
            verifyObligation opts
                prog
                spec.modName
                name
                "measure"
                goal
                (\() -> runGoalProof prog goal (proveFormulaAuto 2 ctx goal))
                |> Result.mapError (\msg -> fail ("Failed termination obligation " ++ Spec.formulaToString goal ++ " (" ++ msg ++ ")"))

        collect item acc =
            Result.map2 (::) item acc
    in
    case Spec.measureObligations prog spec.targetFunc spec.predicate of
        Nothing ->
            Err (fail "Cannot certify termination. Check all dependencies, the measure, and recursive call sites.")

        Just goals ->
            List.indexedMap (prove (List.length goals)) goals
                |> List.foldr collect (Ok [])
                |> Result.andThen
                    (\evidence ->
                        case Spec.admitMeasured prog spec.targetFunc spec.predicate (List.map .theorem evidence) of
                            Nothing ->
                                Err (fail "Spec.admitMeasured rejected measure theorems")

                            Just next ->
                                if List.isEmpty evidence then
                                    Ok ( next, [ registration spec.modName spec.declName description ] )

                                else
                                    Ok ( next, List.map .result evidence )
                    )


processTheorems : Options -> Program -> List RawProofDecl -> ( List ProofResult, Dict String VerifiedLemma )
processTheorems opts prog decls =
    let
        verify decl ( acc, lemmas ) =
            let
                impl =
                    Node.value decl.func.declaration

                name =
                    Node.value impl.name

                body =
                    Node.value impl.expression

                env =
                    setLocals (Set.fromList decl.paramNames) decl.env

                fullName =
                    decl.env.owner

                ctx =
                    { prog = prog
                    , lemmas = lemmas
                    , hyps = []
                    , paramTypes = decl.paramTypes
                    , selfName = fullName
                    , selfParams = decl.paramNames
                    , recursive = []
                    , decided = Set.empty
                    , witnessBudget = 4096
                    }

                failed goal msg =
                    ( failResult decl.modName name "theorem" goal msg :: acc, lemmas )
            in
            if isMeasureOrRequires env body then
                ( acc, lemmas )

            else
                case extractTopGoal env decl.paramNames body of
                    Err msg ->
                        failed "" msg

                    Ok ( inner, goal ) ->
                        case
                            verifyObligation opts
                                prog
                                decl.modName
                                name
                                "theorem"
                                goal
                                (\() -> buildTopTheorem ctx env decl.paramNames inner goal body)
                        of
                            Err msg ->
                                failed (Spec.formulaToString goal) msg

                            Ok proof ->
                                ( proof.result :: acc
                                , Dict.insert fullName { name = fullName, formula = goal, certificate = proof.cert, origins = proof.origins } lemmas
                                )
    in
    List.foldl verify ( [], Dict.empty ) decls |> Tuple.mapFirst List.reverse


isMeasureOrRequires : LowerEnv -> Expression -> Bool
isMeasureOrRequires env expr =
    case proofCall env expr of
        Just ( "terminatesBy", _ ) ->
            True

        Just ( "requires", _ ) ->
            True

        _ ->
            False


extractTopGoal : LowerEnv -> List String -> Expression -> Result String ( Formula, Formula )
extractTopGoal env params expr =
    extractProofFormula env expr
        |> Result.map
            (\inner ->
                let
                    full =
                        Spec.bindAll env.program env.bindings params inner
                in
                ( inner, full )
            )


extractProofFormula : LowerEnv -> Expression -> Result String Formula
extractProofFormula env rawExpr =
    let
        expr =
            unwrapExpr rawExpr

        branch node =
            extractProofFormula env (Node.value node)
    in
    case expr of
        CaseExpression cb ->
            extractCaseGoal env cb

        IfBlock condition yes no ->
            let
                test =
                    Tuple.first (lowerExpr env condition)
            in
            Result.map2 (\p q -> FAnd (FImplies (FEq test (EBool True)) p) (FImplies (FEq test (EBool False)) q))
                (branch yes)
                (branch no)

        _ ->
            case proofCall env expr of
                Just ( "claim", [ prop, _ ] ) ->
                    lowerProp env prop

                Just ( "when", [ cond, inner ] ) ->
                    branch inner |> Result.map (FImplies (FEq (Tuple.first (lowerExpr env cond)) (EBool True)))

                Just ( "assume", [ prop, inner ] ) ->
                    Result.map2 FImplies (lowerProp env prop) (branch inner)

                Just ( "trivial", [] ) ->
                    Ok FTrue

                _ ->
                    Err "Expected claim, when, assume, trivial, if or case"


type alias Arm =
    { ctor : CtorDecl
    , vars : List String
    , value : Expr
    , env : LowerEnv
    , proof : Expression
    }


type alias Branches =
    { scrut : Expr, sort : Sort, arms : List Arm }


{-| Compile a _single_ decision table shared by goal extraction and
elaboration. Only flat, disjoint constructor patterns plus an optional final
catch-all are supported in proofs. Every source arm must be consumed.
-}
proofBranches : LowerEnv -> Syn.CaseBlock -> Result String Branches
proofBranches env cb =
    let
        scrut =
            Tuple.first (lowerExpr env cb.expression)

        slot p =
            case p of
                PVar _ ->
                    True

                PWild ->
                    True

                _ ->
                    False

        makeArm sort ctor pats catchAll rhs =
            let
                field i p =
                    case p of
                        PVar x ->
                            x

                        _ ->
                            "$field_" ++ Resolve.position rhs ++ "_" ++ String.fromInt i

                names =
                    List.indexedMap field pats

                value =
                    case ctor.name of
                        "True" ->
                            EBool True

                        "False" ->
                            EBool False

                        _ ->
                            ECtor ctor.name (List.map EVar names)

                bound =
                    case catchAll of
                        Nothing ->
                            env.substitutions

                        Just x ->
                            Dict.insert x value env.substitutions

                replacements =
                    case scrut of
                        EVar x ->
                            Dict.insert x value bound

                        _ ->
                            bound
            in
            if not (List.all slot pats) || List.length names /= ctor.arity then
                Err "Nested or malformed constructor patterns in proof cases are unsupported"

            else if List.length names /= Set.size (Set.fromList names) || List.any (\x -> Set.member x env.locals) names then
                Err "Duplicate or shadowing case binding"

            else
                Typing.judge env.program [ env.bindings ] [ ( value, sort ) ]
                    |> Result.map
                        (\bindings ->
                            Arm ctor
                                names
                                value
                                { env | locals = Set.union env.locals (Set.fromList names), substitutions = replacements, bindings = bindings }
                                (Node.value rhs)
                        )

        build sort decl =
            let
                choose remaining acc source =
                    let
                        explicit name pats rhs rest =
                            case List.partition (\ctor -> ctor.name == name) remaining of
                                ( [ ctor ], others ) ->
                                    makeArm sort ctor pats Nothing rhs
                                        |> Result.andThen (\arm -> choose others (Dict.insert name arm acc) rest)

                                _ ->
                                    Err ("Unknown or redundant proof case " ++ name)

                        fallback binding rhs rest =
                            if not (List.isEmpty rest) || List.isEmpty remaining then
                                Err "Redundant proof case or misplaced catch-all"

                            else
                                List.foldl
                                    (\ctor accResult ->
                                        Result.map2 (Dict.insert ctor.name)
                                            (makeArm sort ctor (List.repeat ctor.arity PWild) binding rhs)
                                            accResult
                                    )
                                    (Ok acc)
                                    remaining
                    in
                    case source of
                        [] ->
                            if List.isEmpty remaining then
                                Ok acc

                            else
                                Err "Missing proof case"

                        ( Node _ raw, rhs ) :: rest ->
                            case lowerPattern env raw of
                                PBool b ->
                                    explicit
                                        (if b then
                                            "True"

                                         else
                                            "False"
                                        )
                                        []
                                        rhs
                                        rest

                                PCtor name pats ->
                                    explicit name pats rhs rest

                                PWild ->
                                    fallback Nothing rhs rest

                                PVar x ->
                                    fallback (Just x) rhs rest

                                _ ->
                                    Err "Unsupported proof pattern"
            in
            choose decl.ctors Dict.empty cb.cases
                |> Result.map (\arms -> Branches scrut sort (List.filterMap (\ctor -> Dict.get ctor.name arms) decl.ctors))
    in
    Typing.infer env.program env.bindings scrut
        |> Result.andThen
            (\sort ->
                Dict.get (Typing.typeName sort) env.program.types
                    |> Result.fromMaybe ("Unknown proof case type " ++ Typing.describe sort)
                    |> Result.andThen (build sort)
            )


extractCaseGoal : LowerEnv -> Syn.CaseBlock -> Result String Formula
extractCaseGoal env cb =
    let
        extract arm rest =
            Result.map2 (\g tail -> ( arm.value, g ) :: tail) (extractProofFormula arm.env arm.proof) rest

        validate scrut branches =
            case branches of
                [] ->
                    Err "Empty case expression in proof"

                ( value, first ) :: rest ->
                    let
                        general =
                            case scrut of
                                EVar v ->
                                    antiUnifyBranchGoals v value first rest

                                _ ->
                                    first

                        matches ( actual, written ) =
                            case scrut of
                                EVar v ->
                                    Spec.substFormula v actual general == written

                                _ ->
                                    written == general
                    in
                    if List.all matches branches then
                        Ok general

                    else
                        Err "A written case claim or assumption differs from the specialization of the inferred goal"
    in
    proofBranches env cb
        |> Result.andThen
            (\branches ->
                List.foldr extract (Ok []) branches.arms |> Result.andThen (validate branches.scrut)
            )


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

        FReach _ _ ->
            formula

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
            if x.name == v then
                formula

            else
                FForAll x (abstractExprInFormula v patExpr p)

        FExists x p ->
            if x.name == v then
                formula

            else
                FExists x (abstractExprInFormula v patExpr p)


lowerProp : LowerEnv -> Node Expression -> Result String Formula
lowerProp env (Node _ raw) =
    let
        term node =
            Tuple.first (lowerExpr env node)

        quantifier ctor node =
            case unwrapExpr (Node.value node) of
                LambdaExpression lam ->
                    lowerQuantifier env ctor lam

                _ ->
                    Err "Quantifiers expect a lambda expression"
    in
    case proofCall env raw of
        Just ( "equal", [ a, b ] ) ->
            Ok (FEq (term a) (term b))

        Just ( "evaluates", [ a, b ] ) ->
            Ok (FEval (term a) (term b))

        Just ( "true", [] ) ->
            Ok FTrue

        Just ( "false", [] ) ->
            Ok FFalse

        Just ( "not", [ p ] ) ->
            Result.map FNot (lowerProp env p)

        Just ( "and", [ p, q ] ) ->
            Result.map2 FAnd (lowerProp env p) (lowerProp env q)

        Just ( "or", [ p, q ] ) ->
            Result.map2 FOr (lowerProp env p) (lowerProp env q)

        Just ( "implies", [ p, q ] ) ->
            Result.map2 FImplies (lowerProp env p) (lowerProp env q)

        Just ( "forAll", [ lam ] ) ->
            quantifier FForAll lam

        Just ( "exists", [ lam ] ) ->
            quantifier FExists lam

        _ ->
            Err "Expected a Proof.Prop combinator (equal, evaluates, true, false, not, and, or, implies, forAll, exists)"


lowerQuantifier : LowerEnv -> (Binder -> Formula -> Formula) -> Syn.Lambda -> Result String Formula
lowerQuantifier env ctor lam =
    let
        ( names, wrappers, locals ) =
            lowerArgPatterns env lam.args env.locals

        term =
            Tuple.first (lowerExpr (setLocals locals env) lam.expression)
                |> (\body -> List.foldr (\wrap -> wrap) body wrappers)
                |> (\body -> List.foldr ELam body names)
    in
    case names of
        [ name ] ->
            if Set.member name env.locals then
                Err "Quantifiers require a fresh binding"

            else
                Typing.infer env.program env.bindings term
                    |> Result.andThen
                        (\scheme ->
                            case Typing.arguments scheme of
                                [ sort ] ->
                                    lowerProp (parameterEnv { env | bindings = Dict.insert name sort env.bindings } names lam.args) lam.expression
                                        |> Result.map (ctor (Binder name sort))

                                _ ->
                                    Err "Invalid quantifier body"
                        )

        _ ->
            Err "Quantifiers require exactly one parameter"


{-| Peel ordinary Elm application syntax once. Resolve the head in the
lexical scope before assigning any special meaning to a combinator.
-}
proofCall : LowerEnv -> Expression -> Maybe ( String, List (Node Expression) )
proofCall env raw =
    let
        collect expr args =
            case unwrapExpr expr of
                Application (head :: rest) ->
                    collect (Node.value head) (rest ++ args)

                OperatorApplication "<|" _ f arg ->
                    collect (Node.value f) (arg :: args)

                OperatorApplication "|>" _ arg f ->
                    collect (Node.value f) (arg :: args)

                FunctionOrValue modParts name ->
                    if lowerName env modParts name == EGlobal ("Proof." ++ name) then
                        Just ( name, args )

                    else
                        Nothing

                _ ->
                    Nothing
    in
    collect raw []


matchProofCall : LowerEnv -> String -> Expression -> Maybe (List (Node Expression))
matchProofCall env expected raw =
    case proofCall env raw of
        Just ( name, args ) ->
            if name == expected then
                Just args

            else
                Nothing

        Nothing ->
            Nothing


setLocals : Set String -> LowerEnv -> LowerEnv
setLocals locs env =
    { env | locals = locs }



-- PROOF ELABORATION -> CHECK.CERTIFICATE + SPEC.REPLAYSTEPS


buildTopTheorem : ProofCtx -> LowerEnv -> List String -> Formula -> Formula -> Expression -> Result ProofError Draft
buildTopTheorem ctx env params innerGoal fullGoal bodyExpr =
    runGoalProof ctx.prog
        fullGoal
        (\b ->
            elaborateProofExpr ctx env innerGoal bodyExpr b
                |> Result.andThen (\( i, next ) -> wrapForAlls ctx.paramTypes params i next)
        )


elaborateBoolCase : ProofCtx -> Formula -> Branches -> Builder -> Result ProofError ( Int, Builder )
elaborateBoolCase ctx goal branches b =
    let
        prove arm acc =
            let
                test =
                    FEq branches.scrut arm.value
            in
            emitChecked (NAssume test) acc
                |> Result.andThen
                    (\( i, next ) ->
                        let
                            local =
                                { ctx | hyps = ( test, i ) :: ctx.hyps }
                        in
                        case branches.scrut of
                            EVar x ->
                                elaborateProofExpr local arm.env (Spec.substFormula x arm.value goal) arm.proof next
                                    |> Result.andThen (\( j, out ) -> substVarBack x arm.value goal i j out)

                            _ ->
                                elaborateProofExpr local arm.env goal arm.proof next
                    )
    in
    case branches.arms of
        [ yes, no ] ->
            prove yes b
                |> Result.andThen
                    (\( i, next ) ->
                        prove no next |> Result.andThen (\( j, out ) -> emitChecked (NBoolCases branches.scrut i j) out)
                    )

        _ ->
            Err (Failure "Incomplete Bool case")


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


inductionBinder : ProofCtx -> String -> String -> Formula -> Binder
inductionBinder ctx name var body =
    let
        inferred =
            Spec.checkFormula ctx.prog [ ctx.paramTypes ] body |> Result.withDefault Dict.empty

        fallback =
            case Dict.get name ctx.prog.types |> Maybe.andThen (.ctors >> List.head) of
                Just ctor ->
                    Dict.get ctor.name (Dict.union ctx.prog.constructors Typing.constructors)
                        |> Maybe.map Typing.result
                        |> Maybe.withDefault (Named name [])

                Nothing ->
                    Named name []

        sort =
            Dict.get var (Dict.union ctx.paramTypes inferred)
                |> Maybe.andThen
                    (\t ->
                        if Typing.typeName t == name then
                            Just t

                        else
                            Nothing
                    )
                |> Maybe.withDefault fallback
    in
    Binder var sort


{-| Move dependent hypotheses inside the induction predicate. The IH of
each recursive field then has its own argument vector and proof index.
Specializing back at the scrutinee discharges the original hypotheses.
-}
elaborateAdtCase : ProofCtx -> Formula -> Branches -> Builder -> Result ProofError ( Int, Builder )
elaborateAdtCase ctx goal branches initial =
    let
        variable =
            case branches.scrut of
                EVar x ->
                    x

                _ ->
                    freshIdent (Set.union (Elm.freeVars branches.scrut) (Spec.formulaFreeVars goal)) "$scrut"

        ( dependent, independent ) =
            List.partition (\( h, _ ) -> Set.member variable (Spec.formulaFreeVars h)) ctx.hyps

        conditions =
            case branches.scrut of
                EVar _ ->
                    List.map Tuple.first dependent

                _ ->
                    [ FEq branches.scrut (EVar variable) ]

        body =
            List.foldr FImplies goal conditions

        specialize arm call =
            case call of
                At args i ->
                    At (List.map (Elm.subst variable arm.value) args) i

                InContainer parent h ->
                    InContainer parent (Spec.substFormula variable arm.value h)

        assumeIH ( descent, h ) res =
            let
                call i =
                    case descent of
                        Spec.Direct child ->
                            At (List.map (EVar >> Elm.subst variable (EVar child)) ctx.selfParams) i

                        Spec.Guarded ->
                            InContainer variable h
            in
            res
                |> Result.andThen
                    (\( local, b ) ->
                        emitChecked (NAssume h) b
                            |> Result.map
                                (\( i, next ) ->
                                    ( { local
                                        | hyps = ( h, i ) :: local.hyps
                                        , recursive =
                                            if List.member variable ctx.selfParams then
                                                call i :: local.recursive

                                            else
                                                local.recursive
                                      }
                                    , next
                                    )
                                )
                    )

        prove arm assumptions local b =
            case assumptions of
                [] ->
                    elaborateProofExpr local arm.env (Spec.substFormula variable arm.value goal) arm.proof b

                h :: rest ->
                    let
                        specialized =
                            Spec.substFormula variable arm.value h
                    in
                    emitChecked (NAssume specialized) b
                        |> Result.andThen
                            (\( i, next ) ->
                                extend local specialized i next |> Result.andThen (\( more, out ) -> prove arm rest more out)
                            )
                        |> Result.andThen (\( i, next ) -> emitChecked (NDischarge specialized i) next)

        reapply ( _, hypothesis ) result =
            result |> Result.andThen (\( i, b ) -> emitChecked (NModusPonens i hypothesis) b)

        go arms reversed b =
            case arms of
                [] ->
                    let
                        vars =
                            List.map (\a -> ( a.ctor.name, a.vars )) branches.arms

                        rule =
                            NInduct (Typing.typeName branches.sort) (Binder variable branches.sort) body vars (List.reverse reversed)
                    in
                    emitChecked rule b
                        |> Result.andThen (\( i, next ) -> emitChecked (NForAllElim branches.scrut i) next)
                        |> Result.andThen
                            (\( i, next ) ->
                                case branches.scrut of
                                    EVar _ ->
                                        List.foldl reapply (Ok ( i, next )) dependent

                                    _ ->
                                        emitChecked (NRefl branches.scrut) next
                                            |> Result.andThen (\( j, out ) -> emitChecked (NModusPonens i j) out)
                            )

                arm :: rest ->
                    let
                        children =
                            Spec.inductionHypotheses ctx.prog (Binder variable branches.sort) body arm.ctor.name arm.vars

                        start =
                            { ctx | hyps = independent, paramTypes = arm.env.bindings, recursive = List.map (specialize arm) ctx.recursive }
                    in
                    List.foldl assumeIH (Ok ( start, b )) children
                        |> Result.andThen (\( local, next ) -> prove arm conditions local next)
                        |> Result.andThen (\( i, next ) -> go rest (i :: reversed) next)
    in
    go branches.arms [] initial


wrapForAlls : Typing.Context -> List String -> Int -> Builder -> Result ProofError ( Int, Builder )
wrapForAlls types params idx b0 =
    List.foldr
        (\p res ->
            res |> Result.andThen (\( curIdx, bAcc ) -> emitChecked (NForAllIntro (Binder p (Dict.get p types |> Maybe.withDefault (Generic p))) curIdx) bAcc)
        )
        (Ok ( idx, b0 ))
        params


elaborateProofExpr : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateProofExpr ctx env goal rawExpr b0 =
    let
        expr =
            unwrapExpr rawExpr

        implication written inner expected b =
            case expected of
                FImplies p q ->
                    if written /= p then
                        Err (Failure "Written assumption differs from the required antecedent")

                    else
                        emitChecked (NAssume p) b
                            |> Result.andThen
                                (\( i, next ) ->
                                    extend ctx p i next |> Result.andThen (\( local, out ) -> elaborateProofExpr local env q (Node.value inner) out)
                                )
                            |> Result.andThen (\( i, next ) -> emitChecked (NDischarge p i) next)

                _ ->
                    Err (Failure "Expected an implication goal")

        read =
            lowerProp env >> Result.mapError Failure
    in
    case expr of
        CaseExpression cb ->
            proofBranches env cb
                |> Result.mapError Failure
                |> Result.andThen
                    (\branches ->
                        if branches.sort == Typing.bool then
                            elaborateBoolCase ctx goal branches b0

                        else
                            elaborateAdtCase ctx goal branches b0
                    )

        IfBlock cond yes no ->
            case goal of
                FAnd left right ->
                    let
                        test =
                            Tuple.first (lowerExpr env cond)
                    in
                    implication (FEq test (EBool True)) yes left b0
                        |> Result.andThen
                            (\( i, next ) ->
                                implication (FEq test (EBool False)) no right next
                                    |> Result.andThen (\( j, out ) -> emitChecked (NAndIntro i j) out)
                            )

                _ ->
                    Err (Failure "Expected both conditional proof paths")

        _ ->
            case proofCall env expr of
                Just ( "claim", [ prop, steps ] ) ->
                    read prop
                        |> Result.andThen
                            (\written ->
                                if written == goal then
                                    elaborateSteps ctx env goal (Node.value steps) b0

                                else
                                    Err (Failure "Written claim differs from the required proposition")
                            )

                Just ( "when", [ cond, inner ] ) ->
                    implication (FEq (Tuple.first (lowerExpr env cond)) (EBool True)) inner goal b0

                Just ( "assume", [ prop, inner ] ) ->
                    read prop |> Result.andThen (\written -> implication written inner goal b0)

                Just ( "trivial", [] ) ->
                    if goal == FTrue then
                        emitChecked NTrueIntro b0

                    else
                        Err (Failure "trivial proves only True")

                _ ->
                    Err (Failure "Unsupported proof expression")



-- TACTIC / STEPS ELABORATION


elaborateSteps : ProofCtx -> LowerEnv -> Formula -> Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateSteps ctx env goal rawSteps b0 =
    case proofCall env rawSteps of
        Just ( "todo", [] ) ->
            Err (HoleError goal (List.map Tuple.first ctx.hyps))

        Just ( "refl", [] ) ->
            proveByCompute 300 ctx goal b0

        Just ( "compute", [ fuelNode ] ) ->
            case unwrapExpr (Node.value fuelNode) of
                Integer n ->
                    if Elm.validFuel n then
                        proveBounded n goal b0

                    else
                        Err (Failure "compute fuel outside the supported range")

                _ ->
                    Err (Failure "compute expects a nonnegative integer literal")

        Just ( "rewrite", [ proofRefNode, restNode ] ) ->
            elaborateRewrite False ctx env goal proofRefNode restNode b0

        Just ( "rewriteRev", [ proofRefNode, restNode ] ) ->
            elaborateRewrite True ctx env goal proofRefNode restNode b0

        Just ( "use", [ proofRefNode ] ) ->
            elaborateUse ctx env goal proofRefNode b0

        Just ( "split", [ lNode, rNode ] ) ->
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

        Just ( "left", [ sNode ] ) ->
            case goal of
                FOr p q ->
                    elaborateSteps ctx env p (Node.value sNode) b0
                        |> Result.andThen (\( pIdx, b1 ) -> emitChecked (NOrLeft q pIdx) b1)

                _ ->
                    Err (Failure "left requires a disjunction (`or`) goal")

        Just ( "right", [ sNode ] ) ->
            case goal of
                FOr p q ->
                    elaborateSteps ctx env q (Node.value sNode) b0
                        |> Result.andThen (\( qIdx, b1 ) -> emitChecked (NOrRight p qIdx) b1)

                _ ->
                    Err (Failure "right requires a disjunction (`or`) goal")

        Just ( "impossible", [] ) ->
            emitContradiction ctx goal b0

        Just ( "discriminate", [ proofRefNode ] ) ->
            resolveEquality ctx env proofRefNode b0
                |> Result.andThen
                    (\( eqIdx, b1 ) ->
                        emitChecked (NCtorDisj eqIdx) b1
                            |> Result.andThen (\( fIdx, b2 ) -> emitChecked (NExFalso goal fIdx) b2)
                    )

        Just ( "inject", [ idxNode, proofRefNode, restNode ] ) ->
            elaborateInject ctx env goal idxNode proofRefNode restNode b0

        Just ( "byCases", [ condNode, tNode, fNode ] ) ->
            let
                ( condExpr, _ ) =
                    lowerExpr env condNode
            in
            elaborateByCases ctx env goal condExpr (Node.value tNode) (Node.value fNode) b0

        Just ( "induct", [ varNode ] ) ->
            case Tuple.first (lowerExpr env varNode) of
                EVar vName ->
                    proveByStructuralInduct 2 ctx vName goal b0

                _ ->
                    Err (Failure "induct expects a variable parameter")

        Just ( "natInduct", [ varNode, baseNode, stepNode ] ) ->
            case Tuple.first (lowerExpr env varNode) of
                EVar vName ->
                    elaborateNatInduct ctx env goal vName (Node.value baseNode) (Node.value stepNode) b0

                _ ->
                    Err (Failure "natInduct expects an Int variable")

        Just ( "omega", [] ) ->
            emitOmega ctx goal b0

        Just ( "simp", [ listNode ] ) ->
            elaborateSimp ctx env goal (Node.value listNode) b0

        Just ( "auto", [] ) ->
            proveFormulaAuto 5 ctx goal b0

        _ ->
            Err (Failure "Unrecognized Proof.Steps tactic")


elaborateInject : ProofCtx -> LowerEnv -> Formula -> Node Expression -> Node Expression -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
elaborateInject ctx env goal idxNode proofRef rest b =
    case unwrapExpr (Node.value idxNode) of
        Integer idx ->
            resolveEquality ctx env proofRef b
                |> Result.andThen (\( eq, next ) -> emitChecked (NCtorInj idx eq) next)
                |> Result.andThen
                    (\( i, next ) ->
                        case Array.get i next.facts of
                            Nothing ->
                                Err (Failure "Missing injection result")

                            Just fact ->
                                elaborateSteps { ctx | hyps = ( Spec.conclusionOf fact, i ) :: ctx.hyps } env goal (Node.value rest) next
                    )

        _ ->
            Err (Failure "inject expects a nonnegative integer literal")


proveBounded : Int -> Formula -> Builder -> Result ProofError ( Int, Builder )
proveBounded fuel goal b =
    case goal of
        FTrue ->
            emitChecked NTrueIntro b

        FForAll x body ->
            proveBounded fuel body b |> Result.andThen (\( i, next ) -> emitChecked (NForAllIntro x i) next)

        FEval a z ->
            emitEvalChain fuel a z b

        FEq a z ->
            let
                ( left, l ) =
                    reduceToNormal b.prog fuel a

                ( right, r ) =
                    reduceToNormal b.prog fuel z
            in
            if Elm.equivalent l r then
                emitChecked (NCompute left right a z) b

            else
                Err (Failure "compute exhausted its explicit reduction budget")

        _ ->
            Err (Failure "compute requires an equality or evaluation goal")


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
                                                { ctx | hyps = ( bodyGoal, hIH ) :: ( nonNegHyp, hNN ) :: ctx.hyps, recursive = [ At (List.map EVar ctx.selfParams) hIH ] }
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
    resolveEquality ctx env proofRefNode b0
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
                            case Array.get eqIdx b2.facts |> Maybe.map Spec.conclusionOf of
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
                case Array.get refIdx b1.facts |> Maybe.map Spec.conclusionOf of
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
        applyNext remaining curGoal bAcc =
            case remaining of
                [] ->
                    proveFormulaAuto 1 ctx curGoal bAcc

                n :: rest ->
                    resolveEquality ctx env n bAcc
                        |> Result.andThen
                            (\( eqIdx, b1 ) ->
                                case Array.get eqIdx b1.facts |> Maybe.map Spec.conclusionOf of
                                    Just (FEq eqL eqR) ->
                                        rewriteGoalWithEq eqIdx eqL eqR curGoal (\g2 bNext -> applyNext rest g2 bNext) b1

                                    _ ->
                                        Err (Failure "simp requires verified equality lemmas")
                            )
    in
    case unwrapExpr listExpr of
        ListExpr items ->
            applyNext items goal b0

        _ ->
            Err (Failure "simp expects a literal list of lemmas")


resolveEquality : ProofCtx -> LowerEnv -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
resolveEquality ctx env node b =
    resolveProofRef ctx env node b
        |> Result.andThen (\( i, next ) -> dischargeImplications ctx i next)


resolveProofRef : ProofCtx -> LowerEnv -> Node Expression -> Builder -> Result ProofError ( Int, Builder )
resolveProofRef ctx env refNode b0 =
    case unrollApp (Tuple.first (lowerExpr env refNode)) of
        ( EGlobal refName, args ) ->
            if refName == ctx.selfName then
                firstJust (recursiveReference ctx args b0) ctx.recursive
                    |> Maybe.withDefault (Err (Failure "Recursive proof call must use the strict structural subterm or natural predecessor in its original argument position"))

            else
                case Dict.get refName ctx.lemmas of
                    Just lemma ->
                        spliceLemma lemma b0
                            |> Result.andThen (instantiateWithArgs args)

                    Nothing ->
                        Err (Failure ("Unknown or unverified proof/lemma reference " ++ refName ++ " (circular or out-of-order references are forbidden)"))

        _ ->
            Err (Failure "Proof reference must name a verified lemma or induction hypothesis")


{-| A nested call has two proof obligations. The actual arguments must
match the original parameter vector, and the chosen child must occur in
the case value. The latter is proved by primitive evaluation steps.
-}
recursiveReference : ProofCtx -> List Expr -> Builder -> RecursiveCall -> Maybe (Result ProofError ( Int, Builder ))
recursiveReference ctx args b call =
    let
        argument parent =
            let
                pairs =
                    List.map2 Tuple.pair ctx.selfParams args
            in
            if List.length args == List.length ctx.selfParams && List.all (\( x, actual ) -> x == parent || actual == EVar x) pairs then
                firstJust
                    (\( name, actual ) ->
                        if name == parent then
                            Just actual

                        else
                            Nothing
                    )
                    pairs

            else
                Nothing

        locate child prefix value =
            case value of
                ECtor "::" [ h, t ] ->
                    if h == child then
                        Just ( [ child, Elm.listFrom (List.reverse prefix) (ECtor "[]" []), t ], List.length prefix + 1 )

                    else
                        locate child (h :: prefix) t

                _ ->
                    Nothing

        instance child guard =
            case guard of
                FForAll _ (FForAll _ (FForAll _ (FImplies (FEval _ children) _))) ->
                    locate child [] children

                FForAll _ (FImplies (FEval _ (ECtor "Just" [ value ])) _) ->
                    if child == value then
                        Just ( [ child ], 0 )

                    else
                        Nothing

                _ ->
                    Nothing

        apply idx ( terms, fuel ) =
            instantiateWithArgs terms ( idx, b )
                |> Result.andThen
                    (\( i, next ) ->
                        case Array.get i next.facts |> Maybe.map Spec.conclusionOf of
                            Just (FImplies (FEval start end) _) ->
                                emitEvalChain fuel start end next
                                    |> Result.andThen (\( j, out ) -> emitChecked (NModusPonens i j) out)

                            _ ->
                                Err (Failure "Expected a guarded induction hypothesis")
                    )
    in
    case call of
        At expected i ->
            if args == expected then
                Just (Ok ( i, b ))

            else
                Nothing

        InContainer parent guard ->
            Maybe.map2 apply
                (findHyp guard ctx.hyps)
                (argument parent |> Maybe.andThen (\child -> instance child guard))


{-| Keep the identity of every node in a transitive import. A diamond of
lemma uses contributes each original node once, even when two imports have
different local indices for their shared dependency.
-}
spliceLemma : VerifiedLemma -> Builder -> Result ProofError ( Int, Builder )
spliceLemma lemma initial =
    let
        go nodes indices b last =
            case nodes of
                [] ->
                    case last of
                        Just idx ->
                            Ok ( idx, b )

                        Nothing ->
                            Err (Failure ("Empty lemma certificate: " ++ lemma.name))

                node :: rest ->
                    let
                        index =
                            Array.length indices

                        origin =
                            Dict.get index lemma.origins |> Maybe.withDefault ( lemma.name, index )

                        remap i =
                            Array.get i indices |> Maybe.withDefault -1
                    in
                    case Dict.get origin b.imports of
                        Just old ->
                            go rest (Array.push old indices) b (Just old)

                        Nothing ->
                            case emitChecked (mapCertNode remap node) b of
                                Err e ->
                                    Err e

                                Ok ( idx, next ) ->
                                    go rest
                                        (Array.push idx indices)
                                        { next | imports = Dict.insert origin idx next.imports, origins = Dict.insert idx origin next.origins }
                                        (Just idx)
    in
    case Dict.get lemma.name initial.lemmaCache of
        Just old ->
            Ok ( old, initial )

        Nothing ->
            go lemma.certificate.nodes Array.empty initial Nothing
                |> Result.map (\( i, b ) -> ( i, { b | lemmaCache = Dict.insert lemma.name i b.lemmaCache } ))


mapCertNode : (Int -> Int) -> CertNode -> CertNode
mapCertNode s node =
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

        NDelta e ->
            NDelta e

        NStepRaw e ->
            NStepRaw e

        NEvalRefl e ->
            NEvalRefl e

        NEvalTrans i j ->
            NEvalTrans (s i) (s j)

        NFinish i ->
            NFinish (s i)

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


instantiateWithArgs : List Expr -> ( Int, Builder ) -> Result ProofError ( Int, Builder )
instantiateWithArgs args ( idx, b ) =
    case args of
        [] ->
            Ok ( idx, b )

        arg :: rest ->
            emitChecked (NForAllElim arg idx) b
                |> Result.andThen (instantiateWithArgs rest)


dischargeImplications : ProofCtx -> Int -> Builder -> Result ProofError ( Int, Builder )
dischargeImplications ctx idx b0 =
    case Array.get idx b0.facts |> Maybe.map Spec.conclusionOf of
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


{-| When applying a quantified induction hypothesis, unfold the left
application until its argument corresponding to the quantified variable is
visible. The kernel checks both specialization and the two conversions.
-}
usePointwise : ProofCtx -> Int -> Binder -> Formula -> Maybe Binder -> Formula -> Builder -> Result ProofError ( Int, Builder )
usePointwise ctx idx from premise to target b =
    case ( premise, target ) of
        ( FEq lhs _, FEq actual _ ) ->
            let
                ( fn, args ) =
                    unrollApp lhs

                find remaining current =
                    let
                        ( head, received ) =
                            unrollApp current

                        candidate =
                            if head == fn && List.length received == List.length args then
                                List.map2 Tuple.pair args received
                                    |> firstJust
                                        (\( formal, supplied ) ->
                                            if formal == EVar from.name then
                                                Just supplied

                                            else
                                                Nothing
                                        )

                            else
                                Nothing

                        next () =
                            if remaining <= 0 then
                                Nothing

                            else
                                Elm.stepRaw ctx.prog current |> Maybe.andThen (find (remaining - 1))
                    in
                    case candidate of
                        Just value ->
                            if Elm.subst from.name value lhs == current then
                                Just value

                            else
                                next ()

                        Nothing ->
                            next ()
            in
            case find 12 actual of
                Nothing ->
                    Err (Failure "No matching pointwise specialization")

                Just arg ->
                    emitChecked (NForAllElim arg idx) b
                        |> Result.andThen
                            (\( i, next ) ->
                                bridgeFactToGoal ctx i (Spec.substFormula from.name arg premise) target next
                            )
                        |> Result.andThen
                            (\( i, next ) ->
                                case to of
                                    Nothing ->
                                        Ok ( i, next )

                                    Just binder ->
                                        emitChecked (NForAllIntro binder i) next
                            )

        _ ->
            Err (Failure "Expected pointwise equality")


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
            emitChecked (NForAllElim (EVar x.name) factIdx) b0
                |> Result.andThen
                    (\( instIdx, b1 ) ->
                        let
                            instConcl =
                                Spec.substFormula y.name (EVar x.name) yBody
                        in
                        if instConcl == xBody then
                            emitChecked (NForAllIntro x instIdx) b1

                        else
                            bridgeFactToGoal ctx instIdx instConcl xBody b1
                                |> Result.andThen (\( bodyIdx, b2 ) -> emitChecked (NForAllIntro x bodyIdx) b2)
                    )
                |> resultOrElse (\() -> usePointwise ctx factIdx y yBody (Just x) xBody b0)

        ( FForAll y yBody, FEq _ _ ) ->
            usePointwise ctx factIdx y yBody Nothing goal b0

        ( FEq a b, FEq c d ) ->
            -- Try bridging c == a via Compute, then a == b, then b == d via Compute
            emitComputeEq 200 c a b0
                |> resultOrElse (\() -> convert c a b0)
                |> Result.andThen
                    (\( caIdx, b1 ) ->
                        emitComputeEq 200 b d b1
                            |> resultOrElse (\() -> convert b d b1)
                            |> Result.andThen
                                (\( bdIdx, b2 ) ->
                                    emitChecked (NTrans caIdx factIdx) b2
                                        |> Result.andThen (\( cbIdx, b3 ) -> emitChecked (NTrans cbIdx bdIdx) b3)
                                )
                    )

        _ ->
            Err (Failure ("Lemma conclusion `" ++ Spec.formulaToString factConcl ++ "` does not match goal `" ++ Spec.formulaToString goal ++ "`"))



-- AUTOMATED PROOF SEARCH (`auto`) -> ALWAYS EMITS CHECKED CERTIFICATES


{-| A conjunct is available to tactics only after projection of the
actual proof. Retain the complete hypothesis for exact use and discharge.
-}
extend : ProofCtx -> Formula -> Int -> Builder -> Result ProofError ( ProofCtx, Builder )
extend ctx formula idx b =
    let
        local =
            { ctx | hyps = ( formula, idx ) :: ctx.hyps }
    in
    case formula of
        FAnd left right ->
            emitChecked (NAndLeft idx) b
                |> Result.andThen (\( i, next ) -> extend local left i next)
                |> Result.andThen
                    (\( more, next ) ->
                        emitChecked (NAndRight idx) next
                            |> Result.andThen (\( j, out ) -> extend more right j out)
                    )

        _ ->
            Ok ( local, b )


witnesses : ProofCtx -> Binder -> Formula -> List Expr
witnesses ctx x body =
    let
        terms formula =
            case formula of
                FEq a b ->
                    [ a, b ]

                _ ->
                    []

        add term ( seen, rev ) =
            let
                key =
                    Elm.structuralKey term
            in
            if Set.member key seen || not (Elm.isValue ctx.prog term) || Set.member x.name (Elm.freeVars term) then
                ( seen, rev )

            else
                case Typing.check ctx.prog ctx.paramTypes term x.sort of
                    Err _ ->
                        ( seen, rev )

                    Ok _ ->
                        ( Set.insert key seen, term :: rev )

        constants =
            [ EInt 0, EInt 1, EBool True, EBool False, ECtor "[]" [], ECtor "Nothing" [], EUnit, EString "", EChar 'a' ]

        constructors =
            Dict.get (Typing.typeName x.sort) ctx.prog.types
                |> Maybe.map (.ctors >> List.filter (\c -> c.arity == 0) >> List.map (\c -> ECtor c.name []))
                |> Maybe.withDefault []

        candidates =
            terms body ++ constants ++ constructors ++ List.map EVar (Dict.keys ctx.paramTypes) ++ List.concatMap (Tuple.first >> terms) ctx.hyps

        distinct =
            List.foldl add ( Set.empty, [] ) candidates |> Tuple.second |> List.reverse
    in
    if Set.member x.name (Spec.formulaFreeVars body) then
        distinct

    else
        List.take 1 distinct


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
                                extend ctx p hIdx b1
                                    |> Result.andThen (\( local, out ) -> proveFormulaAuto depth local q out)
                                    |> Result.andThen (\( qIdx, b2 ) -> emitChecked (NDischarge p qIdx) b2)
                            )

                FForAll x body ->
                    -- Check if an alpha-equivalent `FForAll y yBody` is already in `ctx.hyps`!
                    case
                        firstJust
                            (\( hf, hIdx ) ->
                                case hf of
                                    FForAll y yBody ->
                                        if Spec.substFormula y.name (EVar x.name) yBody == body then
                                            Just hIdx

                                        else
                                            Nothing

                                    _ ->
                                        Nothing
                            )
                            ctx.hyps
                    of
                        Just hIdx ->
                            emitChecked (NForAllElim (EVar x.name) hIdx) b0
                                |> Result.andThen (\( eIdx, b1 ) -> emitChecked (NForAllIntro x eIdx) b1)

                        Nothing ->
                            proveFormulaAuto depth { ctx | paramTypes = Dict.insert x.name x.sort ctx.paramTypes } body b0
                                |> Result.andThen (\( bIdx, b1 ) -> emitChecked (NForAllIntro x bIdx) b1)

                FExists x body ->
                    let
                        options =
                            witnesses ctx x body |> List.take ctx.witnessBudget

                        count =
                            List.length options

                        -- Split the remaining search work across alternatives,
                        -- so failed subtrees cannot each spend the whole budget.
                        inner =
                            { ctx | witnessBudget = (ctx.witnessBudget - count) // max 1 count }
                    in
                    tryFirstCandidate
                        (\w ->
                            proveFormulaAuto depth inner (Spec.substFormula x.name w body) b0
                                |> Result.andThen (\( i, b ) -> emitChecked (NExistsIntro w x body i) b)
                        )
                        options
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
                                extend ctx p hIdx b1
                                    |> Result.andThen (\( local, out ) -> emitContradiction local FFalse out)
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

                FReach _ _ ->
                    Err (Failure "Raw reduction is internal")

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


{-| Search for a finite common reduct without assuming termination of
either term. Every transition, including steps before a symbolic block,
must be replayed by the kernel. The search budget is local to refl and
never supplements an explicit compute command.
-}
convert : Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
convert left right b =
    let
        path target current rev remaining =
            if remaining == 0 || not (Elm.withinTermBudget current) || current == target then
                ( current, rev )

            else
                case Elm.stepRaw b.prog current of
                    Nothing ->
                        ( current, rev )

                    Just next ->
                        if next == current then
                            ( current, rev )

                        else
                            path target next (current :: rev) (remaining - 1)

        chain start steps builder =
            let
                follow term res =
                    res
                        |> Result.andThen
                            (\( i, acc ) ->
                                emitChecked (NDelta term) acc
                                    |> Result.andThen (\( j, out ) -> emitChecked (NTrans i j) out)
                            )
            in
            List.foldr follow (emitChecked (NRefl start) builder) steps

        combine ls rs =
            chain left ls b
                |> Result.andThen
                    (\( i, next ) ->
                        chain right rs next
                            |> Result.andThen (\( j, out ) -> emitChecked (NSym j) out)
                            |> Result.andThen (\( j, out ) -> emitChecked (NTrans i j) out)
                    )

        ( l, lsRev ) =
            path right left [] 96
    in
    if Elm.equivalent l right then
        combine lsRev []

    else
        let
            ( r, rsRev ) =
                path left right [] 96
        in
        if Elm.equivalent r left then
            combine [] rsRev

        else if Elm.equivalent l r then
            combine lsRev rsRev

        else
            Err (Failure "No common call-by-value reduct")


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
                    convert a b b0
                        |> resultOrElse (\() -> proveByHypRewriteAndCompute 4 ctx goal b0)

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
                                    let
                                        red =
                                            rewriteAndReduceHyp idx a b bAcc
                                    in
                                    if red.lhs /= a || red.rhs /= b then
                                        ( ( red.idx, red.lhs, red.rhs ) :: base, red.builder )

                                    else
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
    let
        decided expr =
            Set.member (Elm.structuralKey expr) ctx.decided
                || List.any
                    (\( f, _ ) ->
                        case f of
                            FEq a (EBool _) ->
                                a == expr

                            FEq a (ECtor _ _) ->
                                a == expr

                            _ ->
                                False
                    )
                    ctx.hyps

        choose expr proof =
            if decided expr then
                Err (Failure "Case already decided")

            else
                proof { ctx | decided = Set.insert (Elm.structuralKey expr) ctx.decided }

        split expr typeName =
            choose expr
                (\local ->
                    case expr of
                        EVar v ->
                            proveByStructuralInduct depth local v origGoal b0
                                |> resultOrElse (\() -> splitOnTotalExpr depth local typeName expr origGoal b0)

                        _ ->
                            splitOnTotalExpr depth local typeName expr origGoal b0
                )

        boolean test =
            choose test
                (\local ->
                    let
                        branch val b =
                            let
                                h =
                                    FEq test (EBool val)
                            in
                            emitChecked (NAssume h) b
                                |> Result.andThen (\( i, next ) -> proveFormulaAuto depth { local | hyps = ( h, i ) :: local.hyps } origGoal next)
                    in
                    branch True b0
                        |> Result.andThen
                            (\( i, next ) ->
                                branch False next |> Result.andThen (\( j, out ) -> emitChecked (NBoolCases test i j) out)
                            )
                )

        fallback () =
            let
                relevant =
                    Spec.formulaFreeVars simplifiedGoal

                available x =
                    Set.member x relevant && not (decided (EVar x))

                candidates =
                    findBlockingCaseVars ctx.prog simplifiedGoal ++ Dict.keys ctx.paramTypes
            in
            tryFirstCandidate
                (\x -> choose (EVar x) (\local -> proveByStructuralInduct depth local x origGoal b0))
                (List.filter available (dedupStrings candidates))
                (Failure ("Auto could not prove: " ++ Spec.formulaToString origGoal))
    in
    case findUnsplitMaybeMapHyp simplifiedGoal ctx of
        Just expr ->
            split expr "Maybe"

        Nothing ->
            case findBlockingCondition ctx.prog simplifiedGoal of
                Just test ->
                    case findBlockingCaseInExpr ctx.prog test of
                        Just ( expr, typeName ) ->
                            split expr typeName

                        Nothing ->
                            if decided test then
                                fallback ()

                            else
                                boolean test

                Nothing ->
                    case findBlockingCaseScrut ctx.prog simplifiedGoal of
                        Just ( expr, typeName ) ->
                            if decided expr then
                                fallback ()

                            else
                                split expr typeName

                        Nothing ->
                            fallback ()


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
                FEq (EApp (EApp (EGlobal "Maybe.map") _) scrut) (ECtor "Just" _) ->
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
                                    (NInduct typeName (inductionBinder ctx typeName scVar inductBody) inductBody (List.reverse cvAcc) (List.reverse idxAcc))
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
                            Spec.substFormula x.name witness body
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
                |> Maybe.map Typing.typeName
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
                                        (NInduct typeName (inductionBinder ctx typeName varName inductBody) inductBody (List.reverse cvAcc) (List.reverse idxAcc))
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

                                        hypotheses =
                                            Spec.inductionHypotheses ctx.prog (inductionBinder ctx typeName varName inductBody) inductBody ctor.name vars

                                        ( ihHyps, b1 ) =
                                            List.foldl
                                                (\( _, ihF ) ( ha, ba ) ->
                                                    case emitChecked (NAssume ihF) ba of
                                                        Ok ( ihIdx, ba2 ) ->
                                                            ( ( ihF, ihIdx ) :: ha, ba2 )

                                                        Err _ ->
                                                            ( ha, ba )
                                                )
                                                ( [], bAcc )
                                                hypotheses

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
    case Array.get idx b.facts |> Maybe.map Spec.conclusionOf of
        Just (FEq a _) ->
            a

        _ ->
            EUnit


sndEq : Int -> Builder -> Expr
sndEq idx b =
    case Array.get idx b.facts |> Maybe.map Spec.conclusionOf of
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
                        extend ctx p hIdx b1
                            |> Result.andThen (\( local, out ) -> emitOmega local q out)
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
            case expandHypFacts ctx b0 of
                Ok ( additional, next ) ->
                    case findHyp goal (additional ++ ctx.hyps) of
                        Just i ->
                            Ok ( i, next )

                        Nothing ->
                            proveStrictInteger ctx a b b0

                Err _ ->
                    proveStrictInteger ctx a b b0

        FEq (EPrim PLe [ a, b ]) (EBool True) ->
            proveLeWithOmega ctx a b b0

        FEq a b ->
            emitLinearEq ctx a b b0

        _ ->
            Err (Failure ("omega cannot handle non-arithmetic goal: " ++ Spec.formulaToString goal))


proveStrictInteger : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveStrictInteger ctx a b b0 =
    -- Reduce `a < b` to `a + 1 <= b` via AxLeSuccToLt!
    emitOmega ctx (FEq (EPrim PLe [ EPrim PAdd [ a, EInt 1 ], b ]) (EBool True)) b0
        |> Result.andThen
            (\( leIdx, b1 ) ->
                emitChecked (NIntAxiom (AxLeSuccToLt a b)) b1
                    |> Result.andThen (\( axIdx, b2 ) -> emitChecked (NModusPonens axIdx leIdx) b2)
            )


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
                                                                                                    transportLeEq fullAIdx fullBIdx rawA b2Expr leCoreIdx b8
                                                                                                )
                                                                                    )
                                                                        )
                                                            )
                                                )
                                    )
                        )
            )


transportLeEq : Int -> Int -> Expr -> Expr -> Int -> Builder -> Result ProofError ( Int, Builder )
transportLeEq fullAIdx fullBIdx a1 b2 leCoreIdx b0 =
    emitChecked (NSym fullAIdx) b0
        |> Result.andThen
            (\( symA, b1 ) ->
                emitChecked (NSubst "$la" (FEq (EPrim PLe [ EVar "$la", b2 ]) (EBool True)) symA leCoreIdx) b1
                    |> Result.andThen
                        (\( step1, b2_ ) ->
                            emitChecked (NSym fullBIdx) b2_
                                |> Result.andThen
                                    (\( symB, b3 ) ->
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
                                                transportLeEq normAIdx normBIdx a normB normLeIdx b3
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
                EApp (EGlobal "List.length") listExpr ->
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
            FEq (EPrim PLe [ EInt 0, EApp (EGlobal "List.length") (EVar varName) ]) (EBool True)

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
                            EPrim PLe [ EInt 0, EApp (EGlobal "List.length") (ECtor "[]" []) ]

                        tExpr =
                            EVar "$lenT"

                        lenT =
                            EApp (EGlobal "List.length") tExpr

                        lenCons =
                            EApp (EGlobal "List.length") (ECtor "::" [ EVar "$lenH", tExpr ])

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
                                                                                                            (NInduct "List" (Binder varName (Named "List" [ Generic "item" ])) body [ ( "[]", [] ), ( "::", [ "$lenH", "$lenT" ] ) ] [ baseIdx, stepIdx ])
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
                                                emitChecked (NSubst "$l" (FEq (EPrim PLe [ EInt 0, EApp (EGlobal "List.length") (EVar "$l") ]) (EBool True)) eqIdx instIdx) b3
                                            )
                                )

                    else
                        Err (Failure ("Cannot instantiate List.length non-negativity on non-value: " ++ Elm.exprToString listExpr))
            )


expandHypFacts : ProofCtx -> Builder -> Result ProofError ( List ( Formula, Int ), Builder )
expandHypFacts ctx b0 =
    let
        -- Only closed kernel rules produce new edges. In particular a
        -- reversed comparison is an equality for BOTH Boolean results.
        reverse ax idx b =
            emitChecked (NIntAxiom ax) b
                |> Result.andThen (\( i, b1 ) -> emitChecked (NSym i) b1)
                |> Result.andThen (\( j, b2 ) -> emitChecked (NTrans j idx) b2)

        imply ax idx b =
            emitChecked (NIntAxiom ax) b
                |> Result.andThen (\( i, b1 ) -> emitChecked (NModusPonens i idx) b1)

        add proof ( collected, b ) =
            case proof b of
                Err _ ->
                    ( collected, b )

                Ok ( idx, next ) ->
                    case Array.get idx next.facts of
                        Nothing ->
                            ( collected, b )

                        Just fact ->
                            ( ( Spec.conclusionOf fact, idx ) :: collected, next )

        derive ( f, idx ) acc =
            case f of
                FEq (EPrim PGe [ x, y ]) (EBool _) ->
                    add (reverse (AxGeToLe x y) idx) acc

                FEq (EPrim PGt [ x, y ]) (EBool _) ->
                    add (reverse (AxGtToLt x y) idx) acc

                _ ->
                    acc

        weaken ( f, idx ) acc =
            case f of
                FEq (EPrim PLe [ x, y ]) (EBool False) ->
                    add (imply (AxNotLeToGt x y) idx) acc

                FEq (EPrim PLt [ x, y ]) (EBool False) ->
                    add (imply (AxNotLtToLe x y) idx) acc

                _ ->
                    acc

        strict ( f, idx ) acc =
            case f of
                FEq (EPrim PLt [ x, y ]) (EBool True) ->
                    acc
                        |> add (imply (AxLtToLeSucc x y) idx)
                        |> add (imply (AxLtToLe x y) idx)

                _ ->
                    acc

        -- Transport each available inequality to the same endpoint
        -- representation used for goals. Retain the original edge as well.
        normalize ( f, idx ) acc =
            case f of
                FEq (EPrim PLe [ x, y ]) (EBool True) ->
                    let
                        ( fx, a ) =
                            reduceToNormal ctx.prog 150 x

                        ( fy, z ) =
                            reduceToNormal ctx.prog 150 y

                        proof b =
                            emitChecked (NCompute 0 fx a x) b
                                |> Result.andThen
                                    (\( ix, b1 ) ->
                                        emitChecked (NCompute 0 fy z y) b1
                                            |> Result.andThen (\( iy, b2 ) -> transportLeEq ix iy a y idx b2)
                                    )
                    in
                    if a == x && z == y then
                        acc

                    else
                        add proof acc

                _ ->
                    acc

        phase transform ( prev, b ) =
            List.foldl transform ( prev, b ) (prev ++ ctx.hyps)
    in
    ( [], b0 )
        |> phase derive
        |> phase weaken
        |> phase strict
        |> phase normalize
        |> Ok


{-| Build adjacency sets once. Enqueue each reachable vertex once and
share the reversed path with its predecessor. Two lists form a FIFO.
-}
proveLeByTransitivity : ProofCtx -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
proveLeByTransitivity ctx start target b0 =
    let
        key =
            Elm.structuralKey

        add ( fact, idx ) graph =
            case fact of
                FEq (EPrim PLe [ x, y ]) (EBool True) ->
                    Dict.update (key x)
                        (\old -> Just (Dict.insert (key y) ( y, idx ) (Maybe.withDefault Dict.empty old)))
                        graph

                _ ->
                    graph

        edges =
            List.foldl add Dict.empty ctx.hyps

        destination =
            key target

        search front back visited =
            case front of
                [] ->
                    if List.isEmpty back then
                        Nothing

                    else
                        search (List.reverse back) [] visited

                ( cur, path ) :: rest ->
                    if cur == destination then
                        Just (List.reverse path)

                    else
                        let
                            enqueue next edge ( queue, seen ) =
                                if Set.member next seen then
                                    ( queue, seen )

                                else
                                    ( ( next, edge :: path ) :: queue, Set.insert next seen )

                            ( pending, known ) =
                                Dict.foldl enqueue ( back, visited ) (Dict.get cur edges |> Maybe.withDefault Dict.empty)
                        in
                        search rest pending known

        chain cur idx remaining b =
            case remaining of
                [] ->
                    Ok ( idx, b )

                ( next, edge ) :: more ->
                    case
                        emitChecked (NAndIntro idx edge) b
                            |> Result.andThen
                                (\( both, b1 ) ->
                                    emitChecked (NIntAxiom (AxLeTrans start cur next)) b1
                                        |> Result.andThen (\( ax, b2 ) -> emitChecked (NModusPonens ax both) b2)
                                )
                    of
                        Err e ->
                            Err e

                        Ok ( i, out ) ->
                            chain next i more out
    in
    case search [ ( key start, [] ) ] [] (Set.singleton (key start)) of
        Nothing ->
            Err (Failure ("omega could not prove: " ++ Elm.exprToString start ++ " <= " ++ Elm.exprToString target))

        Just [] ->
            emitChecked (NIntAxiom (AxLeRefl start)) b0

        Just (( next, idx ) :: rest) ->
            chain next idx rest b0


rewriteExprWithEqHyps : List ( Formula, Int ) -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
rewriteExprWithEqHyps hyps startExpr b0 =
    let
        -- Orient variable equations toward their definitions, and
        -- composite atoms toward simpler terms. Each hypothesis is used
        -- at most once. Revisit earlier equations after a substitution.
        orient left right =
            case ( left, right ) of
                ( EVar v, _ ) ->
                    if Set.member v (Elm.freeVars right) then
                        ( right, left, True )

                    else
                        ( left, right, False )

                ( _, EVar v ) ->
                    if Set.member v (Elm.freeVars left) then
                        ( left, right, False )

                    else
                        ( right, left, True )

                _ ->
                    if String.length (Elm.structuralKey left) < String.length (Elm.structuralKey right) then
                        ( right, left, True )

                    else
                        ( left, right, False )

        go pending skipped current idx builder =
            case pending of
                [] ->
                    Ok ( idx, current, builder )

                (( FEq a b, proof ) as equation) :: rest ->
                    let
                        ( lhs, rhs, flip ) =
                            orient a b
                    in
                    if lhs == rhs || not (containsExpr lhs current) then
                        go rest (equation :: skipped) current idx builder

                    else
                        let
                            marker =
                                freshIdent (Set.union (Elm.freeVars startExpr) (Elm.freeVars current)) "$e"

                            abstract =
                                replaceExprInExpr lhs (EVar marker) current

                            template =
                                FEq startExpr abstract

                            next =
                                Elm.subst marker rhs abstract

                            direction =
                                if flip then
                                    emitChecked (NSym proof) builder

                                else
                                    Ok ( proof, builder )
                        in
                        if abstract == current || not (Elm.withinTermBudget next) then
                            go rest skipped current idx builder

                        else
                            case direction |> Result.andThen (\( i, acc ) -> emitChecked (NSubst marker template i idx) acc) of
                                Ok ( nextIdx, more ) ->
                                    go (List.reverse skipped ++ rest) [] next nextIdx more

                                Err _ ->
                                    go rest skipped current idx builder

                _ :: rest ->
                    go rest skipped current idx builder
    in
    emitChecked (NRefl startExpr) b0
        |> Result.andThen (\( reflIdx, b1 ) -> go hyps [] startExpr reflIdx b1)


{-| Canonical certified normalizer for integer sums & subtractions:
returns `(eqIdx, normExpr, bNext)` where `eqIdx` proves `FEq expr normExpr`
using ONLY `AxAddZeroRight`, `AxAddZeroLeft`, `AxAddComm`, `AxAddAssoc`,
`AxSubAdd`, `AxAddSub`, `AxSubSelf`, `NCompute`, `NTrans`, `NSubst`.
-}
emitNormalizeLinear : Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitNormalizeLinear expr b0 =
    let
        atom () =
            emitChecked (NRefl expr) b0 |> Result.map (\( i, b ) -> ( i, expr, b ))
    in
    case expr of
        EPrim PAdd [ EPrim PSub [ x, y ], z ] ->
            if y == z then
                emitChecked (NIntAxiom (AxSubAdd x y)) b0 |> Result.andThen (continueNormalization x)

            else
                emitNormalizeAdd (EPrim PSub [ x, y ]) z b0

        EPrim PAdd [ y, EPrim PSub [ x, z ] ] ->
            if y == z then
                emitChecked (NIntAxiom (AxAddComm y (EPrim PSub [ x, z ]))) b0
                    |> Result.andThen
                        (\( i, b ) ->
                            emitChecked (NIntAxiom (AxSubAdd x y)) b
                                |> Result.andThen (\( j, next ) -> emitChecked (NTrans i j) next)
                        )
                    |> Result.andThen (continueNormalization x)

            else
                emitNormalizeAdd y (EPrim PSub [ x, z ]) b0

        EPrim PAdd [ a, b ] ->
            emitNormalizeAdd a b b0

        EPrim PSub [ EPrim PAdd [ x, y ], z ] ->
            if y == z then
                emitChecked (NIntAxiom (AxAddSub x y)) b0 |> Result.andThen (continueNormalization x)

            else
                atom ()

        EPrim PSub [ a, b ] ->
            if a == b then
                emitChecked (NIntAxiom (AxSubSelf a)) b0 |> Result.map (\( i, next ) -> ( i, EInt 0, next ))

            else
                atom ()

        _ ->
            atom ()


continueNormalization : Expr -> ( Int, Builder ) -> Result ProofError ( Int, Expr, Builder )
continueNormalization x ( i, b ) =
    emitNormalizeLinear x b
        |> Result.andThen
            (\( j, normalized, next ) ->
                emitChecked (NTrans i j) next |> Result.map (\( k, out ) -> ( k, normalized, out ))
            )


emitNormalizeAdd : Expr -> Expr -> Builder -> Result ProofError ( Int, Expr, Builder )
emitNormalizeAdd a b b0 =
    emitNormalizeLinear a b0
        |> Result.andThen
            (\( eqA, na, b1 ) ->
                emitNormalizeLinear b b1
                    |> Result.andThen
                        (\( eqB, nb, b2 ) ->
                            emitCongAdd eqA eqB a na b b2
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


emitCongAdd : Int -> Int -> Expr -> Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
emitCongAdd eqA eqB a na b b0 =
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
                                        |> Result.andThen (\( rh, b3 ) -> emitCongAdd rh restEq h h (EPrim PAdd [ t, s2 ]) b3)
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
                emitChecked (NIntAxiom (AxSubAdd x (EInt k))) b0 |> Result.andThen (continueNormalization x)

            else
                emitChecked (NRefl (EPrim PAdd [ elem, target ])) b0 |> Result.map (\( i, b1 ) -> ( i, EPrim PAdd [ elem, target ], b1 ))

        ( EInt m, EPrim PSub [ x, EInt k ] ) ->
            if k == m then
                emitChecked (NIntAxiom (AxAddComm (EInt m) (EPrim PSub [ x, EInt k ]))) b0
                    |> Result.andThen (\( cIdx, b1 ) -> emitChecked (NIntAxiom (AxSubAdd x (EInt k))) b1 |> Result.andThen (\( sIdx, b2 ) -> emitChecked (NTrans cIdx sIdx) b2))
                    |> Result.andThen (continueNormalization x)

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
                                |> Result.andThen (\( comm, b3 ) -> emitChecked (NRefl t) b3 |> Result.andThen (\( rt, b4 ) -> emitCongAdd comm rt (EPrim PAdd [ elem, h ]) (EPrim PAdd [ h, elem ]) t b4))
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
                                                                    |> Result.andThen (\( rh, b10 ) -> emitCongAdd rh recEq h h (EPrim PAdd [ elem, t ]) b10)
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
            compare (Elm.structuralKey a) (Elm.structuralKey b)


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
emitLinearEq ctx a b b0 =
    let
        rewrite () =
            rewriteExprWithEqHyps ctx.hyps a b0
                |> Result.andThen
                    (\( ia, x, b1 ) ->
                        rewriteExprWithEqHyps ctx.hyps b b1
                            |> Result.andThen
                                (\( ib, y, b2 ) ->
                                    normalizeEquality x y b2
                                        |> Result.andThen (\( mid, b3 ) -> emitChecked (NTrans ia mid) b3)
                                        |> Result.andThen
                                            (\( lhs, b4 ) ->
                                                emitChecked (NSym ib) b4
                                                    |> Result.andThen (\( rhs, b5 ) -> emitChecked (NTrans lhs rhs) b5)
                                            )
                                )
                    )
    in
    case findHyp (FEq a b) ctx.hyps of
        Just idx ->
            Ok ( idx, b0 )

        Nothing ->
            case findHyp (FEq b a) ctx.hyps of
                Just idx ->
                    emitChecked (NSym idx) b0

                Nothing ->
                    if List.isEmpty ctx.hyps || a == b then
                        normalizeEquality a b b0

                    else
                        rewrite () |> resultOrElse (\() -> normalizeEquality a b b0)


normalizeEquality : Expr -> Expr -> Builder -> Result ProofError ( Int, Builder )
normalizeEquality a b b0 =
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


processRequires : Options -> Program -> Dict String VerifiedLemma -> List RawProofDecl -> List ProofResult
processRequires opts prog lemmas decls =
    let
        specs =
            List.filterMap (extractTarget "requires" prog) decls

        add item conditions =
            case item of
                Err _ ->
                    conditions

                Ok spec ->
                    Dict.update spec.targetFunc
                        (\old -> Just (FEq spec.predicate (EBool True) :: Maybe.withDefault [] old))
                        conditions

        byTarget =
            List.foldr add Dict.empty specs

        verify item =
            case item of
                Err failure ->
                    [ failure ]

                Ok spec ->
                    checkRequiresSpec opts prog lemmas byTarget spec
    in
    List.concatMap verify specs


checkRequiresSpec : Options -> Program -> Dict String VerifiedLemma -> Dict String (List Formula) -> Target -> List ProofResult
checkRequiresSpec opts prog lemmas contracts spec =
    let
        callers =
            Dict.values prog.funcs
                |> List.filter (\fn -> not (Dict.member fn.name Elm.preludeProgram.funcs || String.contains ".$let_" fn.name))

        sites caller =
            let
                preconditions =
                    Dict.get caller.name contracts |> Maybe.withDefault []

                types =
                    Spec.functionParams prog caller

                at ( extras, guards, args ) =
                    let
                        predicate =
                            Elm.substMany (List.map2 Tuple.pair spec.paramNames args) spec.predicate

                        body =
                            List.foldr FImplies (FEq predicate (EBool True)) guards

                        params =
                            caller.params ++ extras

                        inferred =
                            Spec.checkFormula prog [ types ] body |> Result.withDefault Dict.empty
                    in
                    Ok ( caller.name, Dict.union types inferred, Spec.bindAll prog types params body )
            in
            case Spec.contractSites prog spec.targetFunc (List.length spec.paramNames) caller preconditions of
                Nothing ->
                    [ Err caller.name ]

                Just calls ->
                    List.map at calls

        check i site =
            let
                label caller =
                    spec.declName ++ " @ " ++ caller ++ "#" ++ String.fromInt (i + 1)

                fail caller goal error =
                    failResult spec.modName
                        (label caller)
                        "requires"
                        goal
                        ("Caller " ++ caller ++ " may violate requires precondition of " ++ spec.targetFunc ++ ": " ++ error)
            in
            case site of
                Err caller ->
                    fail caller "" "Cannot certify an escaping or partially applied protected function"

                Ok ( caller, types, goal ) ->
                    let
                        initial =
                            emptyCtx prog

                        ctx =
                            { initial | lemmas = lemmas, paramTypes = types }
                    in
                    case
                        verifyObligation opts
                            prog
                            spec.modName
                            (label caller)
                            "requires"
                            goal
                            (\() -> runGoalProof prog goal (proveFormulaAuto 2 ctx goal))
                    of
                        Ok evidence ->
                            evidence.result

                        Err error ->
                            fail caller (Spec.formulaToString goal) error
    in
    case List.concatMap sites callers of
        [] ->
            [ registration spec.modName spec.declName (spec.targetFunc ++ " requires " ++ Elm.exprToString spec.predicate) ]

        obligations ->
            List.indexedMap check obligations



-- CERTIFICATE CONSTRUCTION


emptyBuilder : Program -> Builder
emptyBuilder prog =
    { prog = prog
    , nodes = []
    , facts = Array.empty
    , lemmaCache = Dict.empty
    , imports = Dict.empty
    , origins = Dict.empty
    }


emptyCtx : Program -> ProofCtx
emptyCtx prog =
    { prog = prog
    , lemmas = Dict.empty
    , hyps = []
    , paramTypes = Dict.empty
    , selfName = ""
    , selfParams = []
    , recursive = []
    , decided = Set.empty
    , witnessBudget = 4096
    }


runGoalProof : Program -> Formula -> (Builder -> Result ProofError ( Int, Builder )) -> Result ProofError Draft
runGoalProof prog goal runner =
    runner (emptyBuilder prog)
        |> Result.map (\( last, b ) -> Draft { goal = goal, nodes = List.take (last + 1) (List.reverse b.nodes) } b.origins)


emitChecked : CertNode -> Builder -> Result ProofError ( Int, Builder )
emitChecked node b =
    case Check.checkNode b.prog b.facts node of
        Nothing ->
            Err (Failure ("Kernel rejected node " ++ String.fromInt (Array.length b.facts) ++ " (" ++ Check.describeNode node ++ ")"))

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
        if Elm.equivalent lEnd rEnd then
            emitChecked (NCompute fuelL fuelR lhs rhs) b0

        else
            -- Also simplify any symbolic self-equalities `(x == x)` via certified `AxEqBoolRefl` + further reduction!
            case ( emitSimplifySelfEqs maxFuel lhs b0, True ) of
                ( Ok ( eqL, lFin, b1 ), _ ) ->
                    case emitSimplifySelfEqs maxFuel rhs b1 of
                        Ok ( eqR, rFin, b2 ) ->
                            if Elm.equivalent lFin rFin then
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

        ELet _ _ rhs b ->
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

        ELet _ _ rhs b ->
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
    if not (Elm.isValue b0.prog target) then
        Err (Failure "Evaluation requires a final value")

    else if start == target then
        emitChecked (NEvalRefl start) b0
            |> Result.andThen (\( i, b ) -> emitChecked (NFinish i) b)

    else
        let
            go remaining cur curIdx bAcc =
                if cur == target then
                    emitChecked (NFinish curIdx) bAcc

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
    let
        free =
            Elm.freeVars needle

        under x body =
            not (Set.member x free) && go body

        inList xs =
            if xs == needle then
                True

            else
                case xs of
                    ECtor "::" [ h, tail ] ->
                        if go h then
                            True

                        else
                            inList tail

                    _ ->
                        go xs

        go expr =
            if expr == needle then
                True

            else
                case expr of
                    ECtor "::" [ _, _ ] ->
                        inList expr

                    ECtor _ args ->
                        List.any go args

                    ERecord fs ->
                        List.any (Tuple.second >> go) fs

                    EAccess r _ ->
                        go r

                    EUpdate r fs ->
                        go r || List.any (Tuple.second >> go) fs

                    ELam x b ->
                        under x b

                    EApp f a ->
                        go f || go a

                    ELet x _ rhs b ->
                        go rhs || under x b

                    EIf c t f ->
                        go c || go t || go f

                    ECase s arms ->
                        go s || List.any (\( p, b ) -> Set.isEmpty (Set.intersect free (Elm.patternVars p)) && go b) arms

                    EPrim _ args ->
                        List.any go args

                    _ ->
                        False
    in
    go hay


containsExprInFormula : Expr -> Formula -> Bool
containsExprInFormula needle formula =
    case formula of
        FEq a b ->
            containsExpr needle a || containsExpr needle b

        FReach _ _ ->
            False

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
    let
        -- Abstract the free occurrences first. The shared substitution
        -- routine then freshens binders that might capture the replacement.
        free =
            Elm.freeVars needle

        marker =
            freshIdent (Set.union free (Elm.freeVars expr)) "$replace"

        under x b =
            if Set.member x free then
                b

            else
                go b

        inList reversed xs =
            if xs == needle then
                Elm.listFrom (List.reverse reversed) (EVar marker)

            else
                case xs of
                    ECtor "::" [ h, tail ] ->
                        inList (go h :: reversed) tail

                    _ ->
                        Elm.listFrom (List.reverse reversed) (go xs)

        arm ( p, b ) =
            if Set.isEmpty (Set.intersect free (Elm.patternVars p)) then
                ( p, go b )

            else
                ( p, b )

        go current =
            if current == needle then
                EVar marker

            else
                case current of
                    ECtor "::" [ _, _ ] ->
                        inList [] current

                    ECtor c args ->
                        ECtor c (List.map go args)

                    ERecord fs ->
                        ERecord (List.map (Tuple.mapSecond go) fs)

                    EAccess r f ->
                        EAccess (go r) f

                    EUpdate r fs ->
                        EUpdate (go r) (List.map (Tuple.mapSecond go) fs)

                    ELam x b ->
                        ELam x (under x b)

                    EApp f a ->
                        EApp (go f) (go a)

                    ELet x signature rhs b ->
                        ELet x signature (go rhs) (under x b)

                    EIf c t f ->
                        EIf (go c) (go t) (go f)

                    ECase s arms ->
                        ECase (go s) (List.map arm arms)

                    EPrim op args ->
                        EPrim op (List.map go args)

                    _ ->
                        current

        template =
            go expr
    in
    if template == expr then
        expr

    else
        Elm.subst marker rep template


replaceExprInFormula : Expr -> Expr -> Formula -> Formula
replaceExprInFormula needle rep formula =
    case formula of
        FTrue ->
            FTrue

        FFalse ->
            FFalse

        FEq a b ->
            FEq (replaceExprInExpr needle rep a) (replaceExprInExpr needle rep b)

        FReach _ _ ->
            formula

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
            if Set.member x.name (Elm.freeVars needle) then
                formula

            else
                FForAll x (replaceExprInFormula needle rep p)

        FExists x p ->
            if Set.member x.name (Elm.freeVars needle) then
                formula

            else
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
