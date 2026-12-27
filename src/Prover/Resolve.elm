module Prover.Resolve exposing
    ( LowerEnv
    , ParsedModule
    , annotation
    , constructor
    , declare
    , environment
    , indexModules
    , issues
    , modules
    , position
    , signature
    , value
    )

{-| Module namespaces, transparent type aliases, and declared signatures.
Constructor names in the core are definition identities. A short name only
has meaning in the lexical environment of the file that used it.
-}

import Dict exposing (Dict)
import Elm.Syntax.Declaration exposing (Declaration(..))
import Elm.Syntax.Exposing as Exposing exposing (Exposing(..), TopLevelExpose(..))
import Elm.Syntax.Expression exposing (Function)
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Import exposing (Import)
import Elm.Syntax.Module as Module
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.TypeAnnotation exposing (TypeAnnotation(..))
import Prover.Elm as Elm exposing (Expr, FuncDecl, Program, Sort(..))
import Prover.Typing as Typing
import Set exposing (Set)


type alias ParsedModule =
    { path : String
    , name : String
    , file : File
    , isProofLib : Bool
    }


type alias Alias =
    { owner : String
    , imports : List (Node Import)
    , params : List String
    , body : TypeAnnotation
    }


type alias Names =
    { values : Dict String String
    , types : Dict String String
    , constructors : Dict String String
    }


type alias Index =
    { local : Dict String Names
    , exported : Dict String Names
    , aliases : Dict String Alias
    , arities : Dict String Int
    , recordAliases : Dict String (List String)
    }


type alias LowerEnv =
    { modName : String
    , owner : String
    , qualifiers : Dict String String
    , visible : Names
    , index : Index
    , locals : Set String
    , lifted : List FuncDecl
    , program : Program
    , bindings : Typing.Context
    , substitutions : Dict String Expr
    }


position : Node a -> String
position (Node range _) =
    String.fromInt range.start.row ++ "_" ++ String.fromInt range.start.column


empty : Names
empty =
    { values = Dict.empty, types = Dict.empty, constructors = Dict.empty }


declNames : Declaration -> List String
declNames decl =
    case decl of
        FunctionDeclaration fn ->
            [ Node.value (Node.value fn.declaration).name ]

        AliasDeclaration al ->
            case Node.value al.typeAnnotation of
                Record _ ->
                    [ "type " ++ Node.value al.name, Node.value al.name ]

                _ ->
                    [ "type " ++ Node.value al.name ]

        CustomTypeDeclaration t ->
            ("type " ++ Node.value t.name) :: List.map (Node.value >> .name >> Node.value) t.constructors

        PortDeclaration sig ->
            [ Node.value sig.name ]

        _ ->
            []


duplicates : List String -> List String
duplicates names =
    List.foldl
        (\name ( seen, errors ) ->
            if Set.member name seen then
                ( seen, name :: errors )

            else
                ( Set.insert name seen, errors )
        )
        ( Set.empty, [] )
        names
        |> Tuple.second


modules : List ParsedModule -> Result (List String) (List ParsedModule)
modules parsed =
    let
        inspect m ( seen, errs ) =
            let
                reserved =
                    if m.isProofLib then
                        let
                            expected =
                                Dict.get "Proof" prelude.exported |> Maybe.map (.values >> Dict.keys) |> Maybe.withDefault []

                            names =
                                List.filterMap
                                    (\(Node _ declaration) ->
                                        case declaration of
                                            FunctionDeclaration fn ->
                                                Just (Node.value (Node.value fn.declaration).name)

                                            _ ->
                                                Nothing
                                    )
                                    m.file.declarations
                        in
                        if List.sort names == expected then
                            []

                        else
                            [ "Module Proof is reserved for the proof combinator library" ]

                    else if List.member m.name [ "Basics", "Maybe", "Result", "List", "String", "Char", "Tuple", "Debug", "Array", "Set", "Dict" ] then
                        [ "Module " ++ m.name ++ " conflicts with a core module" ]

                    else
                        []

                clashes =
                    List.concatMap (Node.value >> declNames) m.file.declarations
                        |> duplicates
                        |> List.map (\name -> "Duplicate declaration " ++ m.name ++ "." ++ name ++ " in " ++ m.path)
            in
            case Dict.get m.name seen of
                Just other ->
                    ( seen, ("Duplicate module " ++ m.name ++ " in " ++ other ++ " and " ++ m.path) :: errs )

                Nothing ->
                    ( Dict.insert m.name m.path seen, reserved ++ clashes ++ errs )

        ( known, problems ) =
            List.foldl inspect ( Dict.empty, [] ) parsed

        order done pending rev =
            case pending of
                [] ->
                    Ok (List.reverse rev)

                _ ->
                    let
                        ready m =
                            List.all
                                (\(Node _ imp) ->
                                    let
                                        dependency =
                                            String.join "." (Node.value imp.moduleName)
                                    in
                                    not (Dict.member dependency known) || Set.member dependency done
                                )
                                m.file.imports

                        ( layer, rest ) =
                            List.partition ready pending
                    in
                    if List.isEmpty layer then
                        Err [ "Cyclic module imports involving " ++ String.join ", " (List.map .name rest) ]

                    else
                        order (List.foldl (.name >> Set.insert) done layer) rest (List.reverse layer ++ rev)
    in
    if List.isEmpty problems then
        order Set.empty parsed []

    else
        Err problems


addValue : String -> String -> Names -> Names
addValue name full names =
    { names | values = Dict.insert name full names.values }


addType : String -> String -> Names -> Names
addType name full names =
    { names | types = Dict.insert name full names.types }


addCtor : String -> String -> String -> Names -> Names
addCtor name full parent names =
    { names | values = Dict.insert name full names.values, constructors = Dict.insert name parent names.constructors }


restrict : Exposing -> Names -> Names
restrict exposure names =
    case exposure of
        All _ ->
            names

        Explicit items ->
            let
                exposesType name =
                    List.any
                        (\(Node _ item) ->
                            case item of
                                TypeOrAliasExpose n ->
                                    n == name

                                TypeExpose te ->
                                    te.name == name

                                _ ->
                                    False
                        )
                        items

                exposesCtor parent =
                    List.any
                        (\(Node _ item) ->
                            case item of
                                TypeExpose te ->
                                    te.name == parent && te.open /= Nothing

                                _ ->
                                    False
                        )
                        items

                visible name _ =
                    case Dict.get name names.constructors of
                        Just parent ->
                            exposesCtor parent

                        Nothing ->
                            Exposing.exposesFunction name exposure || (Dict.member name names.types && exposesType name)
            in
            { values = Dict.filter visible names.values
            , types = Dict.filter (\k _ -> exposesType k) names.types
            , constructors = Dict.filter (\_ parent -> exposesCtor parent) names.constructors
            }


prelude : Index
prelude =
    let
        insert modName f =
            Dict.update modName (\names -> Just (f (Maybe.withDefault empty names)))

        withFunctions =
            Dict.foldl
                (\full _ acc ->
                    case String.split "." full of
                        [ owner, name ] ->
                            insert owner (addValue name full) acc

                        _ ->
                            acc
                )
                Dict.empty
                Typing.builtins

        declareType ( owner, name, full ) =
            insert owner (addType name full)

        withTypes =
            List.foldl declareType
                withFunctions
                [ ( "Basics", "Int", "Int" )
                , ( "Basics", "Bool", "Bool" )
                , ( "Basics", "Order", "Order" )
                , ( "String", "String", "String" )
                , ( "Char", "Char", "Char" )
                , ( "List", "List", "List" )
                , ( "Maybe", "Maybe", "Maybe" )
                , ( "Result", "Result", "Result" )
                , ( "Array", "Array", "Array.Array" )
                , ( "Dict", "Dict", "Dict.Dict" )
                , ( "Set", "Set", "Set.Set" )
                , ( "Proof", "Proof", "Proof.Proof" )
                , ( "Proof", "Prop", "Proof.Prop" )
                , ( "Proof", "Steps", "Proof.Steps" )
                ]

        ( allNames, arities ) =
            Dict.foldl
                (\ty decl ( ns, ars ) ->
                    let
                        owner =
                            if ty == "Order" || ty == "Bool" then
                                "Basics"

                            else
                                ty
                    in
                    List.foldl
                        (\c ( acc, ar ) ->
                            ( insert owner (addCtor c.name c.name ty) acc, Dict.insert c.name c.arity ar )
                        )
                        ( ns, ars )
                        decl.ctors
                )
                ( withTypes, Dict.empty )
                Elm.preludeProgram.types
    in
    { local = allNames, exported = allNames, aliases = Dict.empty, recordAliases = Dict.empty, arities = arities }


indexModules : List ParsedModule -> Index
indexModules mods =
    let
        addModule m idx =
            let
                full n =
                    m.name ++ "." ++ n

                step (Node _ decl) ( names, acc ) =
                    case decl of
                        FunctionDeclaration fn ->
                            let
                                name =
                                    Node.value (Node.value fn.declaration).name
                            in
                            ( addValue name (full name) names, acc )

                        CustomTypeDeclaration t ->
                            let
                                name =
                                    Node.value t.name
                            in
                            List.foldl
                                (\(Node _ ctor) ( ns, i ) ->
                                    let
                                        short =
                                            Node.value ctor.name
                                    in
                                    ( addCtor short (full short) name ns
                                    , { i | arities = Dict.insert (full short) (List.length ctor.arguments) i.arities }
                                    )
                                )
                                ( addType name (full name) names, acc )
                                t.constructors

                        AliasDeclaration al ->
                            let
                                name =
                                    Node.value al.name

                                ns =
                                    addType name (full name) names

                                alias =
                                    { owner = m.name
                                    , imports = m.file.imports
                                    , params = List.map Node.value al.generics
                                    , body = Node.value al.typeAnnotation
                                    }

                                i =
                                    { acc | aliases = Dict.insert (full name) alias acc.aliases }
                            in
                            case alias.body of
                                Record fields ->
                                    ( addValue name (full name) ns
                                    , { i | recordAliases = Dict.insert (full name) (List.map (Node.value >> Tuple.first >> Node.value) fields) i.recordAliases }
                                    )

                                _ ->
                                    ( ns, i )

                        _ ->
                            ( names, acc )

                ( locals, updated ) =
                    List.foldl step ( empty, idx ) m.file.declarations

                shown =
                    restrict (Module.exposingList (Node.value m.file.moduleDefinition)) locals
            in
            { updated
                | local = Dict.insert m.name locals updated.local
                , exported = Dict.insert m.name shown updated.exported
            }
    in
    List.foldl addModule prelude (List.filter (not << .isProofLib) mods)


mergeNames : Bool -> Names -> Names -> Names
mergeNames ambiguous first second =
    let
        merge a b =
            if ambiguous then
                Dict.foldl
                    (\name full acc ->
                        case Dict.get name acc of
                            Just other ->
                                if other == full then
                                    acc

                                else
                                    Dict.insert name ("$ambiguous." ++ name) acc

                            Nothing ->
                                Dict.insert name full acc
                    )
                    b
                    a

            else
                Dict.union a b
    in
    { values = merge first.values second.values
    , types = merge first.types second.types
    , constructors = Dict.union first.constructors second.constructors
    }


environment : String -> List (Node Import) -> Index -> LowerEnv
environment modName imports index =
    let
        imported (Node _ imp) ( mods, names ) =
            let
                original =
                    String.join "." (Node.value imp.moduleName)

                alias =
                    imp.moduleAlias |> Maybe.map (Node.value >> String.join ".") |> Maybe.withDefault original

                published =
                    Dict.get original index.exported |> Maybe.withDefault empty

                visible =
                    imp.exposingList |> Maybe.map (\n -> restrict (Node.value n) published) |> Maybe.withDefault empty
            in
            ( Dict.insert alias original mods, mergeNames True visible names )

        defaults =
            [ "Basics", "Maybe", "Result", "List", "String", "Char", "Tuple", "Debug" ]

        implicit =
            List.foldl
                (\owner ns ->
                    let
                        available =
                            Dict.get owner index.exported |> Maybe.withDefault empty

                        visible =
                            if owner == "Basics" then
                                available

                            else
                                { available | values = Dict.filter (\name _ -> Dict.member name available.constructors) available.values }
                    in
                    mergeNames False visible ns
                )
                empty
                defaults

        ( qualifiers, exposed ) =
            List.foldl imported ( Dict.fromList (List.map (\n -> ( n, n )) defaults), empty ) imports

        own =
            Dict.get modName index.local |> Maybe.withDefault empty
    in
    { modName = modName
    , owner = modName
    , qualifiers = qualifiers
    , visible = mergeNames False own (mergeNames False exposed implicit)
    , index = index
    , locals = Set.empty
    , lifted = []
    , program = Elm.emptyProgram
    , bindings = Dict.empty
    , substitutions = Dict.empty
    }


resolve : (Names -> Dict String String) -> LowerEnv -> List String -> String -> String
resolve namespace env parts name =
    let
        qualifier =
            String.join "." parts

        source =
            if List.isEmpty parts then
                Just env.visible

            else
                Dict.get qualifier env.qualifiers |> Maybe.andThen (\modName -> Dict.get modName env.index.exported)
    in
    source
        |> Maybe.andThen (namespace >> Dict.get name)
        |> Maybe.withDefault ("$unresolved." ++ String.join "." (parts ++ [ name ]))


value : LowerEnv -> List String -> String -> String
value =
    resolve .values


constructor : LowerEnv -> List String -> String -> Maybe ( String, Int )
constructor env parts name =
    let
        full =
            value env parts name
    in
    Dict.get full env.index.arities |> Maybe.map (Tuple.pair full)


annotation : LowerEnv -> TypeAnnotation -> Sort
annotation env =
    let
        go current seen bindings ann =
            let
                recurse =
                    go current seen bindings

                record open fields =
                    Fields open (List.map (\(Node _ ( Node _ k, Node _ v )) -> ( k, recurse v )) fields |> List.sortBy Tuple.first)
            in
            case ann of
                Unit ->
                    Typing.atom "Unit"

                GenericType name ->
                    case Dict.get name bindings of
                        Just bound ->
                            bound

                        Nothing ->
                            case name of
                                "number" ->
                                    Typing.int

                                "comparable" ->
                                    Restricted Elm.Ordered name

                                "appendable" ->
                                    Restricted Elm.Appendable name

                                "compappend" ->
                                    Restricted Elm.OrderedAppend name

                                _ ->
                                    Generic name

                FunctionTypeAnnotation (Node _ a) (Node _ b) ->
                    Typing.arrow (recurse a) (recurse b)

                Record fields ->
                    record Nothing fields

                GenericRecord (Node _ row) (Node _ fields) ->
                    record (Just row) fields

                Tupled parts ->
                    Named
                        (if List.length parts == 2 then
                            "Pair"

                         else
                            "Triple"
                        )
                        (List.map (Node.value >> recurse) parts)

                Typed (Node _ ( parts, short )) params ->
                    let
                        full =
                            resolve .types current parts short

                        args =
                            List.map (Node.value >> recurse) params
                    in
                    case Dict.get full env.index.aliases of
                        Nothing ->
                            Named full args

                        Just alias ->
                            if Set.member full seen || List.length alias.params /= List.length args then
                                Named ("$invalid.alias." ++ full) []

                            else
                                go (environment alias.owner alias.imports env.index)
                                    (Set.insert full seen)
                                    (Dict.fromList (List.map2 Tuple.pair alias.params args))
                                    alias.body
    in
    go env Set.empty Dict.empty


signature : LowerEnv -> Function -> Maybe Sort
signature env fn =
    fn.signature |> Maybe.map (Node.value >> .typeAnnotation >> Node.value >> annotation env)


declare : Index -> ParsedModule -> Program -> Program
declare index m prog =
    let
        env =
            environment m.name m.file.imports index

        full n =
            m.name ++ "." ++ n

        ann n =
            annotation env (Node.value n)

        addSignature name t p =
            { p | signatures = Dict.insert (full name) t p.signatures }

        add (Node _ decl) p =
            case decl of
                FunctionDeclaration fn ->
                    case signature env fn of
                        Just t ->
                            addSignature (Node.value (Node.value fn.declaration).name) t p

                        Nothing ->
                            p

                AliasDeclaration al ->
                    case Node.value al.typeAnnotation of
                        Record fields ->
                            addSignature (Node.value al.name)
                                (List.foldr Typing.arrow (ann al.typeAnnotation) (List.map (Node.value >> Tuple.second >> ann) fields))
                                p

                        _ ->
                            p

                CustomTypeDeclaration t ->
                    let
                        name =
                            full (Node.value t.name)

                        sort =
                            Named name (List.map (Node.value >> Generic) t.generics)

                        lower (Node _ ctor) ( ctors, schemes ) =
                            let
                                identity =
                                    full (Node.value ctor.name)

                                args =
                                    List.map ann ctor.arguments
                            in
                            ( { name = identity, arity = List.length args } :: ctors
                            , Dict.insert identity (List.foldr Typing.arrow sort args) schemes
                            )

                        ( all, signatures ) =
                            List.foldr lower ( [], p.constructors ) t.constructors
                    in
                    Elm.addType { name = name, ctors = all } { p | constructors = signatures }

                _ ->
                    p
    in
    List.foldl add prog m.file.declarations


{-| Resolution also covers declarations whose bodies are never called.
A hidden constructor cannot enter through an explicit exposing list, and
unused annotations must still refer to well-formed, visible types.
-}
issues : Index -> Program -> List ParsedModule -> List String
issues index prog parsed =
    let
        exposures owner names exposure =
            let
                missing (Node _ item) =
                    case item of
                        FunctionExpose name ->
                            if Dict.member name names.values then
                                Nothing

                            else
                                Just name

                        TypeOrAliasExpose name ->
                            if Dict.member name names.types then
                                Nothing

                            else
                                Just name

                        TypeExpose spec ->
                            if Dict.member spec.name names.types && (spec.open == Nothing || List.member spec.name (Dict.values names.constructors)) then
                                Nothing

                            else
                                Just spec.name

                        InfixExpose operator ->
                            Just operator
            in
            case exposure of
                All _ ->
                    []

                Explicit items ->
                    List.filterMap missing items |> List.map (\name -> owner ++ " does not expose " ++ name)

        moduleName imp =
            String.join "." (Node.value imp.moduleName)

        qualifier (Node _ imp) =
            imp.moduleAlias |> Maybe.map (Node.value >> String.join ".") |> Maybe.withDefault (moduleName imp)

        checkImport (Node _ imp) =
            case Dict.get (moduleName imp) index.exported of
                Nothing ->
                    [ "Unresolved import " ++ moduleName imp ]

                Just names ->
                    imp.exposingList |> Maybe.map (Node.value >> exposures (moduleName imp) names) |> Maybe.withDefault []

        inspect m =
            let
                env =
                    environment m.name m.file.imports index

                locals =
                    Dict.get m.name index.local |> Maybe.withDefault empty

                validate name params annotations =
                    let
                        allowed sort =
                            case sort of
                                Named _ args ->
                                    List.all allowed args

                                Generic x ->
                                    List.member x params

                                Restricted _ x ->
                                    List.member x params

                                Rigid _ _ ->
                                    False

                                Fields row fields ->
                                    Maybe.withDefault True (Maybe.map (\x -> List.member x params) row)
                                        && List.all (Tuple.second >> allowed) fields

                        valid ann =
                            let
                                sort =
                                    annotation env (Node.value ann)
                            in
                            Typing.validate prog sort && allowed sort
                    in
                    if List.isEmpty (duplicates params) && List.all valid annotations then
                        []

                    else
                        [ "Invalid or unresolved type declaration " ++ m.name ++ "." ++ name ]

                declaration (Node _ item) =
                    case item of
                        CustomTypeDeclaration t ->
                            validate (Node.value t.name) (List.map Node.value t.generics) (List.concatMap (Node.value >> .arguments) t.constructors)

                        AliasDeclaration al ->
                            validate (Node.value al.name) (List.map Node.value al.generics) [ al.typeAnnotation ]

                        FunctionDeclaration _ ->
                            []

                        _ ->
                            [ "Unsupported top-level declaration in " ++ m.name ]
            in
            exposures m.name locals (Module.exposingList (Node.value m.file.moduleDefinition))
                ++ (List.map qualifier m.file.imports |> duplicates |> List.map (\alias -> "Duplicate module qualifier " ++ alias ++ " in " ++ m.name))
                ++ List.concatMap checkImport m.file.imports
                ++ List.concatMap declaration m.file.declarations
    in
    List.concatMap inspect parsed
