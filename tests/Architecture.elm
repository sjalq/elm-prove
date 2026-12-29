module Architecture exposing (run)

import Dict exposing (Dict)
import Elm.Syntax.Exposing exposing (Exposing(..), TopLevelExpose(..))
import Elm.Syntax.Expression exposing (Expression(..))
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Module as Module
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.Pattern exposing (Pattern(..))
import IO exposing (Context, Task(..), andThen)
import Projects
import Prover.Graph as Graph
import Set exposing (Set)
import Syntax exposing (Expr, Index, Site, bare, ref)


trusted : Dict String (List String)
trusted =
    Dict.fromList
        [ ( "Graph", [ "Dict", "Set" ] )
        , ( "Int64", [] )
        , ( "Numeric", [ "Prover.Int64" ] )
        , ( "Elm", [ "Dict", "Set", "Prover.Graph", "Prover.Int64", "Prover.Numeric" ] )
        , ( "Coverage", [ "Dict", "Set", "Prover.Elm" ] )
        , ( "Sites", [ "Dict", "Set", "Prover.Elm" ] )
        , ( "Typing", [ "Dict", "Set", "Prover.Elm", "Prover.Coverage" ] )
        , ( "Spec", [ "Array", "Dict", "Set", "Prover.Elm", "Prover.Typing", "Prover.Sites", "Prover.Numeric" ] )
        ]


limits : Dict String Int
limits =
    Dict.fromList [ ( "Elm", 3500 ), ( "Typing", 1850 ), ( "Spec", 2050 ), ( "Prove", 300 ) ]


critical : Set String
critical =
    Set.fromList (Dict.keys trusted ++ [ "Check", "Resolve", "Lower", "Goal", "Obligations", "Main", "Cli", "Targets", "Input", "Prove", "Verification" ])


type alias Issue =
    { line : Int, message : String, annotation : Maybe String }


issue : Node a -> String -> Maybe String -> Issue
issue node =
    Issue (Node.range node).start.row


header : String -> File -> Int -> List Issue
header key file count =
    let
        mod =
            Node.value file.moduleDefinition

        problem reason =
            issue file.moduleDefinition reason Nothing

        limit =
            Dict.get key limits |> Maybe.withDefault 1500

        imports node =
            let
                dependency =
                    String.join "." (Node.value (Node.value node).moduleName)
            in
            case Dict.get key trusted of
                Just allowed ->
                    if List.member dependency allowed then
                        Nothing

                    else
                        Just (issue node ("untrusted dependency " ++ dependency) Nothing)

                Nothing ->
                    Nothing

        public name (Node _ item) =
            case item of
                TypeExpose itemType ->
                    itemType.name == name && itemType.open /= Nothing

                _ ->
                    False

        opaque name =
            let
                visible =
                    case Module.exposingList mod of
                        All _ ->
                            True

                        Explicit exposed ->
                            List.any (public name) exposed
            in
            case Syntax.constructors name file of
                Err _ ->
                    [ problem (name ++ " must be a custom type") ]

                Ok _ ->
                    if visible then
                        [ problem (name ++ " must be opaque") ]

                    else
                        []

        private =
            case key of
                "Spec" ->
                    [ "Theorem", "Environment" ]

                "Verification" ->
                    [ "ClosedProof" ]

                "Int64" ->
                    [ "Int64" ]

                _ ->
                    []
    in
    List.concat
        [ if Module.moduleName mod == [ "Prover", key ] then
            []

          else
            [ problem "wrong module name" ]
        , if count <= limit then
            []

          else
            [ problem ("module exceeds " ++ String.fromInt limit ++ " lines") ]
        , List.filterMap imports file.imports
        , List.concatMap opaque private
        ]


type alias Loops =
    { recursive : Dict String (Set String)
    , folds : Set String
    , indexed : Set String
    , accumulators : Set String
    , remainderUses : Set String
    }


follow : Dict String String -> String -> String
follow aliases start =
    let
        chase visited id =
            case Dict.get id aliases of
                Nothing ->
                    id

                Just target ->
                    if Set.member id visited then
                        id

                    else
                        chase (Set.insert id visited) target
    in
    chase Set.empty start


resolve : Index -> Syntax.Scope -> Expr -> String
resolve syntax scope =
    ref scope >> follow syntax.aliases


{-| Use the same graph traversal as declaration inference. Each vertex
is a lexical definition, so sibling calls and shadowed names stay distinct.
-}
recursiveGroups : Index -> Dict String (Set String)
recursiveGroups syntax =
    let
        edge site graph =
            let
                name =
                    resolve syntax site.scope site.node

                add id =
                    Dict.update id (Maybe.map (\fn -> { fn | body = Set.insert name fn.body }))
            in
            if Dict.member name syntax.definitions then
                List.foldl add graph site.owners

            else
                graph

        vertices =
            Dict.map (\id _ -> { name = id, body = Set.empty }) syntax.definitions

        group members groups =
            let
                ids =
                    Set.fromList (List.map .name members)

                record fn acc =
                    if Set.isEmpty (Set.intersect ids fn.body) then
                        acc

                    else
                        Dict.insert fn.name ids acc
            in
            List.foldl record groups members
    in
    List.foldl edge vertices syntax.sites |> Graph.components identity |> List.foldl group Dict.empty


loops : Index -> Loops
loops syntax =
    let
        fold name =
            List.member name [ "List.foldl", "List.foldr", "Array.foldl", "Array.foldr" ]

        callback scope value =
            let
                ( fn, args ) =
                    Syntax.call value

                parameters =
                    case Node.value fn of
                        LambdaExpression lambda ->
                            lambda.args

                        _ ->
                            Dict.get (resolve syntax scope fn) syntax.definitions
                                |> Maybe.map .arguments
                                |> Maybe.withDefault []
            in
            List.drop (List.length args + 1) parameters |> List.take 1 |> List.concatMap Syntax.arguments

        add site state =
            let
                name =
                    resolve syntax site.scope site.node

                ( head, args ) =
                    Syntax.call site.node

                addOwners set =
                    List.foldl Set.insert set site.owners

                bindings =
                    case args of
                        fn :: _ ->
                            if fold (resolve syntax site.scope head) then
                                List.foldl Set.insert state.accumulators (callback site.scope fn)

                            else
                                state.accumulators

                        [] ->
                            state.accumulators
            in
            { state
                | folds =
                    if fold name then
                        addOwners state.folds

                    else
                        state.folds
                , indexed =
                    if List.member name [ "Array.get", "Array.slice", "List.tail", "List.drop" ] then
                        addOwners state.indexed

                    else
                        state.indexed
                , accumulators = bindings
            }

        found =
            List.foldl add (Loops (recursiveGroups syntax) Set.empty Set.empty Set.empty Set.empty) syntax.sites
    in
    { found
        | accumulators = Syntax.sequenceUses syntax found.accumulators
        , remainderUses = Syntax.sequenceUses syntax syntax.remainders
    }


sequenceIssues : Index -> Loops -> Site -> List Issue
sequenceIssues syntax info site =
    let
        reference =
            resolve syntax site.scope

        depends uses value =
            Syntax.expressions value |> List.any (\node -> Set.member (Syntax.key node) uses)

        inside set =
            List.any (\id -> Set.member id set) site.owners

        recursive =
            List.any (\id -> Dict.member id info.recursive) site.owners

        group name =
            Dict.get name info.recursive |> Maybe.withDefault Set.empty

        hazard problem =
            [ issue site.node problem (Just "scale") ]

        append left right =
            let
                ( head, _ ) =
                    Syntax.call left

                name =
                    String.toLower (Syntax.spelling left)
            in
            case Node.value (bare right) of
                ListExpr [ _ ] ->
                    if
                        depends info.accumulators left
                            || (reference left /= "" && (recursive || inside info.folds))
                            || inside (group (reference head))
                            || String.contains "acc" name
                            || String.contains "rev" name
                    then
                        hazard "appends a singleton in a loop"

                    else
                        []

                _ ->
                    []

        linear args =
            case args of
                _ :: collection :: _ ->
                    case Node.value (bare collection) of
                        ListExpr _ ->
                            False

                        _ ->
                            recursive || depends info.accumulators collection

                _ ->
                    recursive

        application () =
            let
                ( head, args ) =
                    Syntax.call site.node

                name =
                    reference head

                members =
                    group name
            in
            if List.isEmpty args then
                []

            else if name == "List.member" && linear args then
                hazard "performs linear membership in a loop"

            else if
                inside members
                    && not (Maybe.map (\id -> Set.member id members) site.tail |> Maybe.withDefault False)
                    && (Set.member name info.indexed || List.any (depends info.remainderUses) args)
            then
                hazard (Syntax.spelling head ++ " recurses over a sequence outside tail position")

            else
                []
    in
    case Node.value site.node of
        OperatorApplication "++" _ left right ->
            append left right

        _ ->
            application ()


policy : String -> Site -> List Issue
policy key site =
    let
        setter ((Node _ ( name, value )) as node) =
            if Node.value name == "isTotal" && ref site.scope value /= "False" then
                Just (issue node "totality belongs to the kernel" Nothing)

            else
                Nothing

        wildcard ( pattern, _ ) =
            case Node.value pattern of
                AllPattern ->
                    Just (issue pattern "undocumented wildcard" (Just "fallback"))

                _ ->
                    Nothing

        fallback =
            case Node.value site.node of
                CaseExpression block ->
                    List.filterMap wildcard block.cases

                _ ->
                    if List.member (ref site.scope site.node) [ "Maybe.withDefault", "Result.withDefault", "withDefault" ] then
                        [ issue site.node "undocumented default" (Just "fallback") ]

                    else
                        []
    in
    (if Set.member key critical then
        fallback

     else
        []
    )
        ++ (if List.member key [ "Spec", "Elm" ] then
                []

            else
                List.filterMap setter (Syntax.fieldValues site.node)
           )


inspect : String -> String -> Result String (List String)
inspect name source =
    let
        check file =
            let
                syntax =
                    Syntax.index file

                info =
                    loops syntax

                comments =
                    Dict.fromList (List.map (\(Node range text) -> ( range.start.row, text )) file.comments)

                documented line annotation =
                    let
                        comment =
                            Dict.get (line - 1) comments |> Maybe.withDefault ""

                        prefix =
                            "-- " ++ annotation ++ "-ok: "

                        reason =
                            String.dropLeft (String.length prefix) comment
                    in
                    String.startsWith prefix comment && String.trimLeft reason == reason && List.length (String.words reason) >= 2

                report finding ( used, problems ) =
                    let
                        add () =
                            ( used, Set.insert (name ++ ".elm:" ++ String.fromInt finding.line ++ " " ++ finding.message) problems )
                    in
                    case finding.annotation of
                        Just annotation ->
                            if not (Set.member finding.line used) && documented finding.line annotation then
                                ( Set.insert finding.line used, problems )

                            else
                                add ()

                        Nothing ->
                            add ()

                issues site =
                    policy name site ++ sequenceIssues syntax info site
            in
            header name file (lines source)
                ++ List.concatMap issues syntax.sites
                |> List.foldl report ( Set.empty, Set.empty )
                |> Tuple.second
                |> Set.toList
    in
    Syntax.parse name source |> Result.map check


lines : String -> Int
lines =
    String.trimRight >> String.lines >> List.length


controls : Task ()
controls =
    let
        bad =
            """module Prover.Spec exposing (..)
import Prover.Prove
import Maybe as M
type Theorem = Theorem
type Environment = Environment
f xs acc =
    case xs of
        h :: rest ->
            if List.member h acc then h :: f rest acc else f rest (acc ++ [ h ])
        _ ->
            M.withDefault [] Nothing
"""

        expect key source expected =
            IO.fromResult (inspect key source)
                |> andThen
                    (\issues ->
                        if List.isEmpty expected then
                            IO.check (source ++ String.join "\n" issues) (List.isEmpty issues)

                        else
                            IO.each (\reason -> IO.check ("Ineffective rule " ++ reason ++ "\n" ++ source) (List.any (String.contains reason) issues)) expected
                    )

        loop args body empty =
            "loop " ++ args ++ " =\n    case xs of\n        x :: rest -> " ++ body ++ "\n        [] -> " ++ empty ++ "\n"

        sum body =
            loop "xs" body "0"

        dedup =
            loop "xs acc" "if member x acc then loop rest acc else loop rest (x :: acc)" "acc"

        mutual body =
            let
                branch name other =
                    sum (body other) |> String.replace "loop xs" (name ++ " xs")
            in
            branch "evenSum" "oddSum" ++ branch "oddSum" "evenSum"

        sample ( definition, expected ) =
            expect "Control" ("module Prover.Control exposing (..)\n" ++ definition ++ "\n") expected

        record body =
            "step x s = " ++ body ++ "\ncollect xs = List.foldl step { items = [], last = 0 } xs"
    in
    IO.all
        [ expect "Spec" bad [ "untrusted dependency", "opaque", "wildcard", "default", "appends", "membership", "tail position" ]
        , IO.each sample
            [ ( sum "x + (rest |> loop)", [ "tail position" ] )
            , ( sum "x + (loop <| rest)", [ "tail position" ] )
            , ( loop "xs acc" "loop rest (acc ++ ([ x ]))" "acc", [ "appends" ] )
            , ( "unique xs = List.foldl (\\x out -> if List.member x out then out else x :: out) [] xs", [ "membership" ] )
            , ( "unique xs = xs |> List.foldl step []\nstep x out = if out |> List.member x then out else x :: out", [ "membership" ] )
            , ( "step x out = out ++ [ x ]\ncollect xs = List.foldl step [] xs", [ "appends" ] )
            , ( "step x out = x :: out\ncollect xs = List.foldl step [] xs", [] )
            , ( sum "let next = rest in x + loop next", [ "tail position" ] )
            , ( sum "let next = rest in loop next", [] )
            , ( sum "let next = identity rest in x + loop next", [ "tail position" ] )
            , ( sum "let next = identity rest in loop next", [] )
            , ( record "{ s | items = s.items ++ [ x ] }", [ "appends" ] )
            , ( record "let items = s.items in if List.member x items then s else { s | items = x :: items }", [ "membership" ] )
            , ( record "if List.member x s.items then s else { s | items = x :: s.items }", [ "membership" ] )
            , ( record "if List.member x [ s.last ] then s else { s | last = x }", [] )
            , ( "unique xs = List.foldl (\\x out -> if List.member x (0 :: out) then out else x :: out) [] xs", [ "membership" ] )
            , ( "unique xs = List.foldl (\\x out -> let seen = 0 :: out in if List.member x seen then out else x :: out) [] xs", [ "membership" ] )
            , ( sum "x + loop (identity rest)", [ "tail position" ] )
            , ( sum "loop (identity rest)", [] )
            , ( mutual (\other -> "x + " ++ other ++ " rest"), [ "oddSum recurses", "evenSum recurses" ] )
            , ( mutual (\other -> other ++ " rest"), [] )
            , ( loop "xs acc" "let contains = List.member in if contains x acc then loop rest acc else loop rest (x :: acc)" "acc", [ "membership" ] )
            , ( loop "xs acc" "let contains = List.member in if contains x [1,2] then loop rest acc else loop rest (x :: acc)" "acc", [] )
            , ( "unique xs = let reduce = List.foldl in reduce (\\x out -> if List.member x out then out else x :: out) [] xs", [ "membership" ] )
            , ( "collect xs = let reduce = List.foldl in reduce (\\x out -> x :: out) [] xs", [] )
            , ( "import List exposing (..)\n" ++ dedup, [ "membership" ] )
            , ( "import List exposing (..)\nmember x out = False\n" ++ dedup, [] )
            , ( sum "rest |> loop", [] )
            , ( sum "loop <| rest", [] )
            , ( "pick xs = List.foldl (\\x out -> if List.member x ([ 1, 2 ]) then out else x :: out) [] xs", [] )
            ]
        ]


opacity : Context -> Task ()
opacity ctx =
    let
        check dir =
            let
                write name definition =
                    IO.write (dir ++ "/" ++ name ++ ".elm")
                        ("module " ++ name ++ " exposing (..)\nimport Prover.Elm as Elm\nimport Prover.Spec as Spec\nimport Prover.Verification as Proof\n\nenvironment = Spec.prelude\nregistered = Proof.Registered { moduleName = \"App\", name = \"ok\" } \"no obligations\"\nvalue = " ++ definition ++ "\n")

                reject ( name, definition, expected ) =
                    let
                        specific p =
                            List.member p.title [ "TYPE MISMATCH", "NAMING ERROR" ] && String.contains expected p.message

                        relevant e =
                            e.moduleName == name && List.any specific e.problems
                    in
                    write name definition
                        |> andThen (\_ -> Projects.compileError dir (name ++ ".elm"))
                        |> andThen (List.any relevant >> IO.check (name ++ " must be unrepresentable via " ++ expected))
            in
            IO.all
                [ Projects.manifest ctx.root dir
                , IO.copy (ctx.root ++ "/src/Prover") (dir ++ "/Prover")
                , write "Control" "Spec.step environment Spec.RTrueIntro []"
                , IO.compile dir "Control.elm" "/dev/null"
                , IO.each reject
                    [ ( "MissingProof", "Proof.Verified Nothing", "ClosedProof" )
                    , ( "UncheckedProgram", "Spec.step (Spec.prepare Elm.preludeProgram) Spec.RTrueIntro []", "Environment" )
                    , ( "RawProgram", "Spec.step Elm.preludeProgram Spec.RTrueIntro []", "Environment" )
                    , ( "FakeAdmission", "Spec.Environment Elm.preludeProgram", "Environment" )
                    ]
                ]
    in
    IO.temporary (ctx.work ++ "/opacity-") check


run : Context -> Task ()
run ctx =
    let
        dir =
            ctx.root ++ "/src/Prover/"

        inspectFile name =
            let
                checked source =
                    IO.fromResult (inspect name source)
                        |> IO.map
                            (\problems ->
                                ( if Dict.member name trusted then
                                    lines source

                                  else
                                    0
                                , problems
                                )
                            )
            in
            IO.read (dir ++ name ++ ".elm") |> andThen checked

        scan names =
            let
                missing =
                    Set.diff critical (Set.fromList names)

                finish results =
                    let
                        issues =
                            List.concatMap Tuple.second results

                        total =
                            List.sum (List.map Tuple.first results)
                    in
                    IO.all
                        [ IO.check (String.join "\n" issues) (List.isEmpty issues)
                        , opacity ctx
                        , IO.log ("AST and opacity checks passed for " ++ String.fromInt (List.length names) ++ " modules. Kernel and type checker use " ++ String.fromInt total ++ " lines.")
                        ]
            in
            IO.check ("Missing " ++ String.join ", " (Set.toList missing)) (Set.isEmpty missing)
                |> andThen (\_ -> IO.collect inspectFile names)
                |> andThen finish
    in
    controls
        |> andThen (\_ -> IO.list dir)
        |> andThen (List.filter (String.endsWith ".elm") >> List.map (String.dropRight 4) >> scan)
