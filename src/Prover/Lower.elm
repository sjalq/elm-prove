module Prover.Lower exposing (Closures, RawProofDecl, SourceFile, localClosure, lowerAllModules, lowerArgPatterns, lowerExpr, lowerFor, lowerName, lowerPattern, parameterEnv, parseAllFiles, unwrapExpr)

{-| Parse and lower Elm source in a resolved lexical environment. Proof scripts
are removed from the program before any of their statements are checked.
-}

import Dict exposing (Dict)
import Elm.Parser
import Elm.Syntax.Declaration exposing (Declaration(..))
import Elm.Syntax.Expression as Syn exposing (Expression(..), Function, LetDeclaration(..))
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Module as SynModule
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.Pattern as SynPat
import Prover.Elm as Elm exposing (Expr(..), FuncDecl, Pattern(..), PrimOp(..), Program, Sort(..))
import Prover.Graph as Graph
import Prover.Numeric as Num
import Prover.Resolve as Resolve exposing (LowerEnv, ParsedModule)
import Prover.Spec as Spec exposing (Environment)
import Prover.Typing as Typing
import Set exposing (Set)


type alias SourceFile =
    { path : String
    , content : String
    }


type alias RawProofDecl =
    { modName : String
    , env : LowerEnv
    , func : Function
    , paramNames : List String
    , paramTypes : Typing.Context
    }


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


type alias Closures =
    Dict String ( String, FuncDecl )


type alias Scripts =
    { declarations : List RawProofDecl, rejected : List ( String, String, String ), closures : Closures }


lowerAllModules : List ParsedModule -> Result (List String) ( Environment, Scripts )
lowerAllModules =
    lowerFor Num.Exact


lowerFor : Num.Target -> List ParsedModule -> Result (List String) ( Environment, Scripts )
lowerFor target parsed =
    let
        mods =
            List.filter (not << .isProofLib) parsed

        index =
            Resolve.indexModules mods

        declared =
            List.foldl (Resolve.declare index) (Elm.preludeFor target) mods

        lower m ( prog, envs ) =
            let
                env =
                    Resolve.environment m.name m.file.imports index

                next =
                    lowerAppModule env m.file prog
            in
            ( next, ( m, env ) :: envs )

        ( ( lowered, closures ), reversed ) =
            List.foldl lower ( ( declared, Dict.empty ), [] ) mods

        ( typed, inferenceErrors ) =
            inferDeclarations lowered

        proofs =
            List.concatMap
                (\( m, env ) -> extractProofDecls m.name { env | program = typed } m.file)
                (List.reverse reversed)

        scripts =
            Set.fromList (List.map (\d -> d.env.owner) proofs)

        ordinary name _ =
            not (Set.member name scripts)

        cycles =
            Elm.initializationErrors (Dict.diff lowered.funcs Elm.preludeProgram.funcs)

        classify decl acc =
            case Dict.get decl.env.owner cycles of
                Nothing ->
                    { acc | declarations = decl :: acc.declarations }

                Just reason ->
                    { acc | rejected = ( decl.modName, Node.value (Node.value decl.func.declaration).name, reason ) :: acc.rejected }

        program =
            { typed | funcs = Dict.filter ordinary typed.funcs, signatures = Dict.filter ordinary typed.signatures }

        checkScript name =
            Dict.get name typed.funcs |> Maybe.andThen (Typing.declarationError Typing.Script typed)

        problems =
            Resolve.issues index declared mods
                ++ Dict.values (Dict.filter ordinary cycles)
                ++ List.reverse inferenceErrors
                ++ List.filterMap checkScript (Set.toList scripts)
    in
    if List.isEmpty problems then
        Spec.prepare program |> Result.map (\checked -> ( checked, List.foldr classify (Scripts [] [] closures) proofs ))

    else
        Err problems


{-| Infer missing signatures in dependency order. Proof scripts are checked
here and erased. The kernel validates all remaining bodies and signatures.
-}
inferDeclarations : Program -> ( Program, List String )
inferDeclarations prog =
    let
        userFunctions =
            Dict.diff prog.funcs Elm.preludeProgram.funcs

        pending =
            Dict.filter (\name _ -> not (Dict.member name prog.signatures)) userFunctions

        infer group ( p, errors ) =
            case Typing.checkGroup Typing.Script p group of
                Ok schemes ->
                    ( { p | signatures = Dict.union schemes p.signatures }, errors )

                Err problem ->
                    ( p, problem :: errors )
    in
    List.foldl infer ( prog, [] ) (Graph.components Elm.globals pending)


lowerAppModule : LowerEnv -> File -> ( Program, Closures ) -> ( Program, Closures )
lowerAppModule baseEnv file prog =
    List.foldl
        (\(Node _ decl) (( pAcc, closures ) as state) ->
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
                                    , isTotal = False
                                    }
                            in
                            ( Elm.addFunc recDecl pAcc, closures )

                        Nothing ->
                            state

                FunctionDeclaration fn ->
                    let
                        impl =
                            Node.value fn.declaration

                        fullName =
                            baseEnv.modName ++ "." ++ Node.value impl.name

                        ( params, body, lifted ) =
                            lowerFuncImpl baseEnv fullName impl.arguments impl.expression

                        p2 =
                            List.foldl (Tuple.second >> Elm.addFunc) pAcc lifted
                                |> Elm.addFunc
                                    { name = fullName
                                    , params = params
                                    , body = body
                                    , isTotal = False
                                    }
                    in
                    ( p2, List.foldl (\pair -> Dict.insert (Tuple.second pair).name pair) closures lifted )

                -- fallback-ok: Type declarations are collected by Resolve before body lowering.
                _ ->
                    state
        )
        prog
        file.declarations


lowerFuncImpl : LowerEnv -> String -> List (Node SynPat.Pattern) -> Node Expression -> ( List String, Expr, List ( String, FuncDecl ) )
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


{-| Check source binders against the declaring module before lowering
renames parameters and lifts closures. Imported values may be shadowed.
-}
binder : LowerEnv -> String -> String
binder env name =
    if Set.member name env.locals || Dict.member name env.substitutions || Dict.get name env.visible.values == Just (env.modName ++ "." ++ name) then
        "$shadowing." ++ name

    else
        name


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
                            go (idx + 1) rest (binder env v :: pAcc) wAcc (Set.insert v locAcc)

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

        -- fallback-ok: A non-parenthesized pattern is already unwrapped.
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
            PVar (binder env v)

        SynPat.ParenthesizedPattern (Node _ inner) ->
            lowerPattern env inner

        SynPat.AsPattern (Node _ inner) (Node _ aliasName) ->
            PAs (lowerPattern env inner) (binder env aliasName)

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

                -- fallback-ok: Unsupported tuple arities become a rejected constructor.
                _ ->
                    PCtor "$unsupported.tuple-pattern" []

        SynPat.NamedPattern qref subPats ->
            case ( Resolve.value env qref.moduleName qref.name, subPats ) of
                ( "True", [] ) ->
                    PBool True

                ( "False", [] ) ->
                    PBool False

                ( full, args ) ->
                    PCtor full (List.map (Node.value >> lowerPattern env) args)

        SynPat.RecordPattern names ->
            PRecord (List.map (\(Node _ name) -> ( name, binder env name )) names)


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
                    if n == 0 then
                        ( EApp (EGlobal "Basics.negate") (EInt 0), env2 )

                    else
                        ( EInt (negate n), env2 )

                -- fallback-ok: Nonliteral negation remains an explicit primitive.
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

                -- fallback-ok: Unsupported tuple arities are rejected during typing.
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
                    ( EGlobal ("$unsupported.empty application at " ++ env.owner), env )

                headNode :: argNodes ->
                    let
                        ( args, env1 ) =
                            -- scale-ok: List.foldl consumes the arguments. Recursion only descends into subexpressions.
                            lowerExprList env argNodes
                    in
                    case Node.value headNode of
                        FunctionOrValue modParts name ->
                            case Resolve.constructor env1 modParts name of
                                Just ( cName, arity ) ->
                                    ( applyCtor cName arity args, env1 )

                                Nothing ->
                                    ( List.foldl (\a f -> EApp f a) (lowerName env1 modParts name) args, env1 )

                        -- fallback-ok: A computed head is lowered as an ordinary expression.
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
                    ELet (binder env name) binding.signature (List.foldr ELam binding.body binding.params) expr

                pattern ->
                    ECase binding.body [ ( pattern, expr ) ]

        order pending ordered lifted =
            case pending of
                [] ->
                    ( List.foldr wrap body (List.reverse ordered), { afterBody | locals = env.locals, lifted = lifted } )

                -- fallback-ok: Process remaining bindings in dependency order.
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

                                            -- fallback-ok: Only named local functions can be lifted for recursion.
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
                                env.owner ++ Elm.localMarker name ++ binding.position

                            replace ( name, binding ) =
                                let
                                    target =
                                        liftedName name binding

                                    ( callParams, argFor ) =
                                        case Dict.get target env.program.funcs of
                                            Just existing ->
                                                ( List.take (List.length existing.params - List.length binding.params) existing.params
                                                  -- fallback-ok: Captured locals without a projection remain variables.
                                                , \c -> Dict.get c env.substitutions |> Maybe.withDefault (EVar c)
                                                )

                                            Nothing ->
                                                ( captured, EVar )
                                in
                                ( name, List.foldl (\c f -> EApp f (argFor c)) (EGlobal target) callParams )

                            replacements =
                                List.map replace funcs

                            lift ( name, binding ) =
                                ( name
                                , { name = liftedName name binding
                                  , params = captured ++ binding.params
                                  , body = Elm.substMany replacements binding.body
                                  , isTotal = False
                                  }
                                )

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


{-| Visit a lifted closure under the guards of its original binding.
An alias referencing that same global introduces no second closure.
-}
localClosure : Closures -> String -> Expr -> Expr
localClosure closures x rhs =
    case Elm.unrollApp rhs of
        ( EGlobal name, args ) ->
            case Dict.get name closures of
                Just ( binding, fn ) ->
                    if binding == x && List.length args < List.length fn.params then
                        Elm.substMany (List.map2 Tuple.pair fn.params args)
                            (List.foldr ELam fn.body (List.drop (List.length args) fn.params))

                    else
                        rhs

                Nothing ->
                    rhs

        -- fallback-ok: An ordinary right hand side remains in the caller.
        _ ->
            rhs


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
        -- fallback-ok: A local without a projected binding remains a variable.
        Dict.get name env.substitutions |> Maybe.withDefault (EVar name)

    else
        case Resolve.constructor env modParts name of
            Just ( ctor, arity ) ->
                applyCtor ctor arity []

            Nothing ->
                EGlobal (Resolve.value env modParts name)


lowerBinOp : String -> Expr -> Expr -> Expr
lowerBinOp op l r =
    let
        -- These names cannot be written by a source program. The operands
        -- stay strict and equivalent claims have the same representation.
        compose first second =
            ELet "$l" Nothing l (ELet "$r" Nothing r (ELam "$x" (EApp (EVar second) (EApp (EVar first) (EVar "$x")))))
    in
    case op of
        "|>" ->
            EApp r l

        "<|" ->
            EApp l r

        ">>" ->
            compose "$l" "$r"

        "<<" ->
            compose "$r" "$l"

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

        -- fallback-ok: An unsupported operator becomes a rejected reference.
        _ ->
            EApp (EApp (EGlobal ("$unsupported." ++ op)) l) r


lowerPrefixOp : String -> Expr
lowerPrefixOp op =
    ELam "$a" (ELam "$b" (lowerBinOp op (EVar "$a") (EVar "$b")))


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
                            -- fallback-ok: Every declaration signature has already passed validation.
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

                -- fallback-ok: Only functions can declare proofs.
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

        -- fallback-ok: An expression without parentheses is already unwrapped.
        _ ->
            expr
