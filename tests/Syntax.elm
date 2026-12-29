module Syntax exposing
    ( Expr
    , Index
    , Scope
    , Site
    , arguments
    , bare
    , call
    , constructors
    , expressions
    , fieldValues
    , functions
    , index
    , key
    , parse
    , ref
    , sequenceUses
    , spelling
    , top
    )

{-| Typed syntax shared by the source guards and mutation gate. Local
references use the position of their declaration. This keeps shadowed
imports and unrelated parameters with the same spelling distinct.
-}

import Dict exposing (Dict)
import Elm.Parser
import Elm.Syntax.Declaration exposing (Declaration(..))
import Elm.Syntax.Exposing exposing (Exposing(..), TopLevelExpose(..))
import Elm.Syntax.Expression exposing (Expression(..), Function, FunctionImplementation, LetDeclaration(..), RecordSetter)
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.Pattern exposing (Pattern(..))
import Set exposing (Set)


type alias Expr =
    Node Expression


type alias Scope =
    Dict String String


type alias Site =
    { node : Expr, scope : Scope, owners : List String, tail : Maybe String }


type alias Index =
    { sites : List Site
    , definitions : Dict String FunctionImplementation
    , remainders : Set String
    , aliases : Dict String String
    }


parse : String -> String -> Result String File
parse name source =
    case Elm.Parser.parseToFile source of
        Ok file ->
            if List.isEmpty file.declarations then
                Err ("No declarations in " ++ name)

            else
                Ok file

        Err errors ->
            Err ("Cannot inspect " ++ name ++ " at " ++ String.join ", " (List.map (\e -> String.fromInt e.row ++ "." ++ String.fromInt e.col) errors))


functions : File -> List Function
functions file =
    List.filterMap
        (\(Node _ declaration) ->
            case declaration of
                FunctionDeclaration fn ->
                    Just fn

                _ ->
                    Nothing
        )
        file.declarations


top : String -> File -> Result String Function
top name file =
    case List.filter (\fn -> Node.value (Node.value fn.declaration).name == name) (functions file) of
        [ fn ] ->
            Ok fn

        _ ->
            Err ("Expected exactly one declaration for " ++ name)


constructors : String -> File -> Result String (List String)
constructors name file =
    let
        declaration (Node _ item) =
            case item of
                CustomTypeDeclaration decl ->
                    if Node.value decl.name == name then
                        Just (List.map (Node.value >> .name >> Node.value) decl.constructors)

                    else
                        Nothing

                _ ->
                    Nothing
    in
    case List.filterMap declaration file.declarations of
        [ first :: rest ] ->
            Ok (List.sort (first :: rest))

        _ ->
            Err ("Missing or ambiguous custom type " ++ name)


bare : Expr -> Expr
bare node =
    case Node.value node of
        ParenthesizedExpression child ->
            bare child

        _ ->
            node


spelling : Expr -> String
spelling node =
    case Node.value (bare node) of
        FunctionOrValue _ name ->
            name

        _ ->
            ""


ref : Scope -> Expr -> String
ref scope node =
    let
        lookup name =
            Dict.get name scope |> Maybe.withDefault name
    in
    case Node.value (bare node) of
        FunctionOrValue [] name ->
            lookup name

        FunctionOrValue parts name ->
            lookup (String.join "." parts) ++ "." ++ name

        _ ->
            ""


{-| A pipe supplies the last argument. Keep the outer node as the call
position so parenthesized tail calls stay in tail position.
-}
call : Expr -> ( Expr, List Expr )
call node =
    let
        walk current args =
            case Node.value current of
                ParenthesizedExpression inner ->
                    walk inner args

                Application (head :: more) ->
                    walk head (more ++ args)

                OperatorApplication "|>" _ value fn ->
                    walk fn (value :: args)

                OperatorApplication "<|" _ fn value ->
                    walk fn (value :: args)

                _ ->
                    ( current, args )
    in
    walk node []


fieldValues : Expr -> List (Node RecordSetter)
fieldValues node =
    case Node.value node of
        RecordExpr fields ->
            fields

        RecordUpdateExpression _ fields ->
            fields

        _ ->
            []


{-| Direct descendants whose scope and return position need no special handling.
-}
children : Expr -> List Expr
children node =
    let
        application () =
            case call node of
                ( _, [] ) ->
                    []

                ( head, args ) ->
                    head :: args
    in
    case Node.value node of
        Application _ ->
            application ()

        OperatorApplication "|>" _ _ _ ->
            application ()

        OperatorApplication "<|" _ _ _ ->
            application ()

        OperatorApplication _ _ a b ->
            [ a, b ]

        Negation arg ->
            [ arg ]

        TupledExpression items ->
            items

        ListExpr items ->
            items

        RecordAccess base _ ->
            [ base ]

        _ ->
            List.map (Node.value >> Tuple.second) (fieldValues node)


expressions : Expr -> List Expr
expressions root =
    let
        local (Node _ declaration) =
            case declaration of
                LetFunction fn ->
                    (Node.value fn.declaration).expression

                LetDestructuring _ body ->
                    body

        visit expression reversed =
            let
                node =
                    bare expression

                below =
                    case Node.value node of
                        IfBlock c t f ->
                            [ c, t, f ]

                        LambdaExpression lambda ->
                            [ lambda.expression ]

                        LetExpression block ->
                            List.map local block.declarations ++ [ block.expression ]

                        CaseExpression block ->
                            block.expression :: List.map Tuple.second block.cases

                        _ ->
                            children node
            in
            List.foldl visit (node :: reversed) below
    in
    List.reverse (visit root [])


key : Node a -> String
key node =
    let
        pos =
            (Node.range node).start
    in
    "@" ++ String.fromInt pos.row ++ "." ++ String.fromInt pos.column


type alias Binding =
    { name : String, id : String, remainder : Bool }


bindings : Bool -> Node Pattern -> List Binding
bindings tail node =
    let
        named name =
            Binding (Node.value name) (key name) tail

        group =
            List.concatMap (bindings False)
    in
    case Node.value node of
        VarPattern name ->
            [ Binding name (key node) tail ]

        AsPattern inner name ->
            named name :: bindings tail inner

        ParenthesizedPattern inner ->
            bindings tail inner

        UnConsPattern head rest ->
            bindings False head ++ bindings True rest

        TuplePattern items ->
            group items

        ListPattern items ->
            group items

        NamedPattern _ items ->
            group items

        RecordPattern fields ->
            List.map named fields

        _ ->
            []


arguments : Node Pattern -> List String
arguments pat =
    List.map .id (bindings False pat)


{-| Follow lexical value dependencies, including transformed aliases.
Use positions to identify references even under nested scopes. A dependency
belongs to the value being defined, not to all of its enclosing functions.
-}
sequenceUses : Index -> Set String -> Set String
sequenceUses syntax roots =
    let
        edge site graph =
            case site.owners of
                owner :: _ ->
                    let
                        name =
                            ref site.scope site.node
                    in
                    case Dict.get owner syntax.definitions of
                        Just fn ->
                            if name /= "" && List.isEmpty fn.arguments then
                                Dict.update name (\old -> Just (owner :: Maybe.withDefault [] old)) graph

                            else
                                graph

                        Nothing ->
                            graph

                [] ->
                    graph

        edges =
            List.foldl edge Dict.empty syntax.sites

        visit seen pending =
            case pending of
                [] ->
                    seen

                name :: rest ->
                    if Set.member name seen then
                        visit seen rest

                    else
                        visit (Set.insert name seen) (Maybe.withDefault [] (Dict.get name edges) ++ rest)

        reached =
            visit Set.empty (Set.toList roots)

        mark site uses =
            if Set.member (ref site.scope site.node) reached then
                Set.insert (key site.node) uses

            else
                uses
    in
    List.foldl mark Set.empty syntax.sites


imports : File -> Scope
imports file =
    let
        openNames name =
            case name of
                "List" ->
                    [ "member", "foldl", "foldr", "tail", "drop" ]

                "Array" ->
                    [ "get", "slice", "foldl", "foldr" ]

                "Maybe" ->
                    [ "withDefault" ]

                "Result" ->
                    [ "withDefault" ]

                _ ->
                    []

        explicit (Node _ item) =
            case item of
                FunctionExpose name ->
                    Just name

                _ ->
                    Nothing

        add (Node _ entry) scope =
            let
                name =
                    String.join "." (Node.value entry.moduleName)

                aliasScope =
                    case entry.moduleAlias of
                        Just aliasName ->
                            Dict.insert (String.join "." (Node.value aliasName)) name scope

                        Nothing ->
                            scope

                exposed =
                    case Maybe.map Node.value entry.exposingList of
                        Just (All _) ->
                            openNames name

                        Just (Explicit items) ->
                            List.filterMap explicit items

                        Nothing ->
                            []
            in
            List.foldl (\fn -> Dict.insert fn (name ++ "." ++ fn)) aliasScope exposed
    in
    List.foldl add Dict.empty file.imports


type Definition
    = Named FunctionImplementation
    | PatternValue (Node Pattern) Expr


index : File -> Index
index file =
    let
        asDefinition (Node _ decl) =
            case decl of
                FunctionDeclaration fn ->
                    Just (Named (Node.value fn.declaration))

                Destructuring pattern expression ->
                    Just (PatternValue pattern expression)

                _ ->
                    Nothing

        local (Node _ decl) =
            case decl of
                LetFunction fn ->
                    Named (Node.value fn.declaration)

                LetDestructuring pattern expression ->
                    PatternValue pattern expression

        bound def =
            case def of
                Named fn ->
                    [ Binding (Node.value fn.name) (key fn.name) False ]

                PatternValue pattern _ ->
                    bindings False pattern

        extend names scope =
            List.foldl (\b -> Dict.insert b.name b.id) scope names

        tails names acc =
            { acc
                | remainders =
                    List.foldl
                        (\b set ->
                            if b.remainder then
                                Set.insert b.id set

                            else
                                set
                        )
                        acc.remainders
                        names
            }

        group scope defs =
            extend (List.concatMap bound defs) scope

        define : Scope -> List String -> Definition -> Index -> Index
        define scope owners def acc =
            case def of
                PatternValue pattern body ->
                    visit scope owners Nothing body (tails (bindings False pattern) acc)

                Named fn ->
                    let
                        id =
                            key fn.name

                        params =
                            List.concatMap (bindings False) fn.arguments

                        aliasName =
                            ref scope fn.expression

                        aliases =
                            if List.isEmpty fn.arguments && aliasName /= "" then
                                Dict.insert id aliasName acc.aliases

                            else
                                acc.aliases

                        next =
                            { acc | definitions = Dict.insert id fn acc.definitions, aliases = aliases }
                    in
                    visit (extend params scope) (id :: owners) (Just id) fn.expression (tails params next)

        visit : Scope -> List String -> Maybe String -> Expr -> Index -> Index
        visit scope owners tail raw acc =
            let
                node =
                    bare raw

                start =
                    { acc | sites = Site node scope owners tail :: acc.sites }

                child =
                    visit scope owners Nothing

                branch =
                    visit scope owners tail

                bind patterns position expr state =
                    let
                        names =
                            List.concatMap (bindings False) patterns
                    in
                    visit (extend names scope) owners position expr (tails names state)
            in
            case Node.value node of
                IfBlock condition yes no ->
                    child condition start |> branch yes |> branch no

                CaseExpression block ->
                    List.foldl (\( pat, body ) -> bind [ pat ] tail body) (child block.expression start) block.cases

                LambdaExpression lambda ->
                    bind lambda.args Nothing lambda.expression start

                LetExpression block ->
                    let
                        defs =
                            List.map local block.declarations

                        locals =
                            group scope defs
                    in
                    visit locals owners tail block.expression (List.foldl (define locals owners) start defs)

                _ ->
                    List.foldl child start (children node)

        topLevel =
            List.filterMap asDefinition file.declarations
    in
    List.foldl (define (group (imports file) topLevel) []) (Index [] Dict.empty Set.empty Dict.empty) topLevel
