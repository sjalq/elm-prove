module BranchMutations exposing (run)

{-| Every constructor in each actual union must have a matching case arm
and mutation. Each mutant must compile and fail the corresponding judgment
from the same complete suite that passed before the edit.
-}

import Dict exposing (Dict)
import Edits
import Elm.Syntax.Expression exposing (Expression(..))
import Elm.Syntax.File exposing (File)
import Elm.Syntax.Node as Node exposing (Node(..))
import Elm.Syntax.Pattern exposing (Pattern(..))
import ElmTests
import IO exposing (Context, Task(..), andThen)
import Projects
import Syntax exposing (Expr)


type Kernel
    = Spec
    | Check


rules : Dict String ( String, String )
rules =
    Dict.fromList
        [ ( "RTrueIntro", ( "Dict.empty FTrue", "Dict.empty FFalse" ) )
        , ( "RAssume", ( "(Dict.singleton (formulaKey p) p)", "Dict.empty" ) )
        , ( "RDischarge", ( "(removeFormula p t.assumptions)", "t.assumptions" ) )
        , ( "RModusPonens", ( "if sameTree (tree p) arg.conclusion then", "if True then" ) )
        , ( "RAndIntro", ( "both a.conclusion b.conclusion", "both b.conclusion a.conclusion" ) )
        , ( "RAndLeft", ( "Both p _", "Both _ p" ) )
        , ( "RAndRight", ( "Both _ q", "Both q _" ) )
        , ( "ROrLeft", ( "mkEither a.conclusion (tree q)", "mkEither (tree q) a.conclusion" ) )
        , ( "ROrRight", ( "mkEither (tree p) b.conclusion", "mkEither b.conclusion (tree p)" ) )
        , ( "ROrElim", ( " && sameTree q (tree q1)", "" ) )
        , ( "RNotIntro", ( "if p == p1 then", "if True then" ) )
        , ( "RNotElim", ( "if sameTree (tree p1) p.conclusion then", "if True then" ) )
        , ( "RExFalso", ( "_ -> Nothing", "_ -> Just (mkThm t.assumptions q)" ) )
        , ( "RRefl", ( "FEq e e", "FEq e (EInt 0)" ) )
        , ( "RSym", ( "mkEq m b a", "mkEq m a b" ) )
        , ( "RTrans", ( "if Elm.equivalent b b2 then", "if True then" ) )
        , ( "RStepTotal", ( "FEq e e2", "FEq e2 e" ) )
        , ( "RStepRaw", ( "FReach e e2", "FEq e e2" ) )
        , ( "RDelta", ( "FEq e next", "FEq next e" ) )
        , ( "REvalRefl", ( "FReach e e", "FEval e e" ) )
        , ( "REvalTrans", ( "if b == b2 then", "if True then" ) )
        , ( "RFinish", ( "if Elm.isValue prog b then", "if True then" ) )
        , ( "RSubst", ( "if sameTree (stripSorts bodyThm.conclusion) (tree (substFormula var a tmpl)) then", "if True then" ) )
        , ( "RCtorDisj", ( "Elm.headsDistinct a b && ", "" ) )
        , ( "RCtorInj", ( "getAt idx args1", "getAt (idx + 1) args1" ) )
        , ( "RForAllIntro", ( "if List.any (\\h -> Set.member x.name (formulaFreeVars h)) (Dict.values t.assumptions) then", "if False then" ) )
        , ( "RForAllElim", ( "if permittedInstance True prog x e bodyFormula then", "if True then" ) )
        , ( "RExistsIntro", ( "if sameTree t.conclusion (tree (substFormula x.name e body)) then", "if True then" ) )
        , ( "RInduct", ( "body ctorVars branchThms", "body [] branchThms" ) )
        , ( "RNatInduct", ( " && sameTree stepThm.conclusion (tree stepExpected)", "" ) )
        , ( "RBoolCases", ( " && sameTree tTrue.conclusion tFalse.conclusion", "" ) )
        , ( "RIntAxiom", ( "(intAxiomFormula ax)", "FTrue" ) )
        ]


type alias Mutation =
    { name : String
    , scope : Expr
    , change : ( String, String )
    , tests : List String
    }


mutation : String -> Expr -> ( String, String ) -> String -> Mutation
mutation name scope edit label =
    Mutation name scope edit [ label ]


expression : File -> String -> Task Expr
expression file name =
    Syntax.top name file |> Result.map (.declaration >> Node.value >> .expression) |> IO.fromResult


branch : Kernel -> ( Node Pattern, Expr ) -> Task Mutation
branch kernel ( pattern, arm ) =
    let
        named head =
            case Node.value head of
                NamedPattern tag _ ->
                    let
                        change edit =
                            Done (mutation tag.name arm edit (String.dropLeft 1 tag.name))
                    in
                    case kernel of
                        Check ->
                            change ( "baseIdx", "(baseIdx + 1)" )

                        Spec ->
                            case Dict.get tag.name rules of
                                Just edit ->
                                    change edit

                                Nothing ->
                                    Failed ("Missing rule mutation for " ++ tag.name)

                _ ->
                    Failed "Expected a named constructor"
    in
    case ( kernel, Node.value pattern ) of
        ( Spec, AllPattern ) ->
            Done (mutation "wrong arity" arm ( "Nothing", "Just (mkThm Dict.empty FTrue)" ) "Arity")

        ( Spec, TuplePattern [ head, _ ] ) ->
            named head

        ( Check, _ ) ->
            named pattern

        _ ->
            Failed "Unrecognized rule pattern"


mutations : Kernel -> File -> Task (List Mutation)
mutations kernel file =
    let
        ( union, dispatcher ) =
            case kernel of
                Spec ->
                    ( "Rule", "inferRule" )

                Check ->
                    ( "CertNode", "expandUsing" )

        cases node =
            case Node.value node of
                CaseExpression block ->
                    Just block.cases

                _ ->
                    Nothing

        extra body =
            case kernel of
                Spec ->
                    expression file "step"
                        |> andThen
                            (\step ->
                                expression file "closed"
                                    |> IO.map
                                        (\closed ->
                                            [ mutation "program" step ( "if sameProgram prog premises then", "if True then" ) "Step rejects"
                                            , mutation "budget" step ( "withinBudget t.conclusion", "True" ) "Step enforces"
                                            , mutation "context" step ( "ruleContext prog rule premises", "Just Dict.empty" ) "BoolCases needs a Boolean"
                                            , Mutation "inherited numeric domain" step ( "inheritDomain rule premises t.domain", "Just t.domain" ) [ "Closed equality cannot generalize", "Unfolded constant cannot generalize" ]
                                            , mutation "closed" closed ( "Dict.isEmpty t.assumptions && ", "" ) "An open assumption"
                                            ]
                                        )
                            )

                Check ->
                    Done
                        [ mutation "swap" body ( "RModusPonens, [ si, sj ]", "RModusPonens, [ sj, si ]" ) "ModusPonens"
                        , mutation "left fuel" body ( "Elm.validFuel fuelL && ", "" ) "Compute rejects a negative"
                        , mutation "right fuel" body ( " && Elm.validFuel fuelR", "" ) "Compute rejects an excessive"
                        ]

        validate constructors body arms =
            let
                expected =
                    case kernel of
                        Spec ->
                            List.sort ("wrong arity" :: constructors)

                        Check ->
                            constructors
            in
            IO.all
                [ IO.check ("Uncovered " ++ dispatcher ++ " branches") (List.sort (List.map .name arms) == expected)
                , IO.check "Rule mutation inventory mismatch" (kernel /= Spec || Dict.keys rules == constructors)
                ]
                |> andThen (\_ -> extra body)
                |> IO.map ((++) arms)

        inspect constructors body =
            case List.filterMap cases (Syntax.expressions body) of
                branches :: _ ->
                    IO.collect (branch kernel) branches |> andThen (validate constructors body)

                [] ->
                    Failed ("No case expression in " ++ dispatcher)
    in
    IO.fromResult (Syntax.constructors union file)
        |> andThen (\constructors -> expression file dispatcher |> andThen (inspect constructors))


inspection : File -> Task (List Mutation)
inspection file =
    let
        discarded =
            [ "argument", "let", "record", "constructor", "nested" ]

        eraseCall =
            ( "strict mode prog arg (FAppArg fn) apply"
            , "if mode /= Raw && mode /= Total && not (isTotalExpr prog arg) then Maybe.withDefault (apply ()) (operand mode prog arg) else strict mode prog arg (FAppArg fn) apply"
            )

        skipTotal =
            ( "case operand mode prog term of"
            , "case (if mode /= Raw && mode /= Total && isTotalExpr prog term then Nothing else operand mode prog term) of"
            )
    in
    expression file "stepCore"
        |> andThen
            (\step ->
                expression file "strict"
                    |> IO.map
                        (\frame ->
                            [ Mutation "lost callee" step eraseCall (List.map ((++) "Blocked call in ") ("bare" :: discarded))
                            , Mutation "discarded operand" frame skipTotal (List.map ((++) "Total strict operand in ") discarded)
                            , Mutation "integer domain" step ( "IntegerStep result []", "Advanced False result" ) [ "Total step cannot generalize", "Delta step cannot generalize", "Unfolded constant cannot generalize" ]
                            ]
                        )
            )


exercise : String -> Task ElmTests.Report -> List String -> ( String, File -> Task (List Mutation) ) -> Task ()
exercise dir execute labels ( name, editsFor ) =
    let
        path =
            dir ++ "/Prover/" ++ name ++ ".elm"

        check mutant report =
            let
                fails prefix item =
                    not item.passed && (String.split " > " item.label |> List.reverse |> List.head |> Maybe.map (String.startsWith prefix) |> Maybe.withDefault False)
            in
            IO.all
                [ IO.check "Invalid mutant suite" (report.error == "" && List.map .label report.results == labels)
                , IO.each (\label -> IO.check ("Survived. Expected " ++ label) (not report.ok && List.any (fails label) report.results)) mutant.tests
                ]

        attempt source mutant =
            Edits.within source mutant.scope mutant.change
                |> IO.fromResult
                |> andThen (IO.write path)
                |> andThen (\_ -> execute)
                |> andThen (check mutant)
                |> IO.label (name ++ "." ++ mutant.name)

        mutate source edits =
            IO.all
                [ IO.each (attempt source) edits
                , IO.write path source
                , IO.log (name ++ " exercised " ++ String.fromInt (List.length edits) ++ " compiled mutations")
                ]

        plan source =
            Syntax.parse name source |> IO.fromResult |> andThen editsFor |> andThen (mutate source)
    in
    IO.read path |> andThen plan


run : Context -> Task ()
run ctx =
    let
        suite dir =
            let
                output =
                    dir ++ "/suite.js"

                execute =
                    ElmTests.build dir output |> andThen (\_ -> ElmTests.execute ctx output 20261228)

                setup main =
                    case String.split "import ProverTest\n" main of
                        [ before, after ] ->
                            IO.write (dir ++ "/TestMain.elm") (before ++ "import KernelCases as ProverTest\n" ++ after)

                        _ ->
                            Failed "Missing suite import"

                runAll control =
                    IO.all
                        [ IO.check "Pristine mutation control failed" (ElmTests.passed control)
                        , IO.each (exercise dir execute (List.map .label control.results)) [ ( "Elm", inspection ), ( "Spec", mutations Spec ), ( "Check", mutations Check ) ]
                        , execute |> andThen (\result -> IO.check "Restored suite differs from control" (result == control))
                        ]
            in
            IO.all
                [ Projects.manifest ctx.tests dir
                , IO.read (ctx.tests ++ "/TestMain.elm") |> andThen setup
                , IO.copy (ctx.tests ++ "/KernelCases.elm") (dir ++ "/KernelCases.elm")
                , IO.copy (ctx.root ++ "/src/Prover") (dir ++ "/Prover")
                ]
                |> andThen (\_ -> execute)
                |> andThen runAll
    in
    IO.temporary (ctx.work ++ "/mutants-") suite
