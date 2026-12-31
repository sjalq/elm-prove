module Course.Lab exposing
    ( Outcome(..)
    , State
    , Verdict(..)
    , files
    , goalsOf
    , init
    , judge
    , reference
    )

{-| What a learner can do with one live prover session, and how the course
decides whether the task was done. Passing is never a string match on the
source: the real prover runs the learner's file, and the goal it extracted has
to be the goal the reference solution produces.
-}

import Course.Engine as Engine exposing (Verdict(..))
import Course.Highlight as Highlight
import Course.Skill exposing (Lab, Pass(..))
import Dict exposing (Dict)


type alias State =
    { body : String
    , outcome : Outcome
    , target : Engine.Target
    , tab : Int
    , hints : Int
    , solved : Bool
    , headerOpen : Bool
    , steps : Maybe ( String, Result String (List Engine.Step) )
    , stepsFull : Bool
    , attack : Maybe ( Engine.Attack, Result String Engine.Audit )
    , reference : Maybe (Dict String (List String))
    }


{-| `Ran` remembers the code that was run, so the page can tell when the
answer on screen is about older code than the editor shows.
-}
type Outcome
    = Idle
    | Waiting
    | Ran String Engine.Report


type Verdict
    = Passed
    | NotYet String


init : Lab -> State
init lab =
    { body = lab.body
    , outcome = Idle
    , target = Engine.Exact
    , tab = 0
    , hints = 0
    , solved = False
    , headerOpen = False
    , steps = Nothing
    , stepsFull = False
    , attack = Nothing
    , reference = Nothing
    }


files : Lab -> String -> List Engine.File
files lab body =
    lab.context ++ [ { path = lab.path, content = lab.header ++ String.trimRight body ++ "\n" } ]


{-| The goals the prover extracts from the reference solution, by proof name.
-}
reference : Lab -> Dict String (List String)
reference lab =
    Engine.run Engine.Exact (files lab lab.solution)
        |> goalsOf


goalsOf : Engine.Report -> Dict String (List String)
goalsOf report =
    report.rows
        |> List.foldl
            (\row ->
                Dict.update (proofName row.name)
                    (\goals -> Just (List.sort (row.goal :: Maybe.withDefault [] goals)))
            )
            Dict.empty


{-| A `requires` contract yields one row per call site, named
`proof @ Module.caller#1`. They all belong to the proof before the `@`.
-}
proofName : String -> String
proofName rowName =
    rowName
        |> String.split " @ "
        |> List.head
        |> Maybe.withDefault rowName


judge : Lab -> Dict String (List String) -> String -> Engine.Report -> Maybe Verdict
judge lab expected body report =
    case lab.pass of
        Explore ->
            Nothing

        StateGoal names ->
            names
                |> firstProblem (stated expected report)
                |> Just

        ProveGoal names ->
            names
                |> firstProblem (proved expected report)
                |> Just

        ProveByHand names forbidden ->
            case List.filter (\word -> List.member word (Highlight.identifiers body)) forbidden of
                word :: _ ->
                    Just (NotYet ("This one is by hand: `" ++ word ++ "` is switched off here."))

                [] ->
                    names
                        |> firstProblem (proved expected report)
                        |> Just

        ProveUsing names required ->
            case
                ( firstProblem (proved expected report) names
                , List.filter (\word -> not (List.member word (Highlight.identifiers body))) required
                )
            of
                ( Passed, word :: _ ) ->
                    Just (NotYet ("That is a proof, and the prover accepts it. But this task is practice for `" ++ word ++ "`, and the proof does not use it."))

                ( verdict, _ ) ->
                    Just verdict

        Repair names ->
            names
                |> firstProblem (repaired expected report)
                |> Just

        Terminates functions ->
            case List.filter (\function -> List.member function report.unproven) functions of
                function :: _ ->
                    Just (NotYet ("`" ++ function ++ "` is still on the list of functions not shown to terminate."))

                [] ->
                    if List.all (.verdict >> isVerified) report.rows && List.isEmpty report.errors then
                        Just Passed

                    else
                        Just (NotYet "A proof in the file is not accepted yet.")

        Holds names ->
            names
                |> firstProblem (held report)
                |> Just


firstProblem : (String -> Verdict) -> List String -> Verdict
firstProblem check names =
    names
        |> List.map check
        |> List.filter ((/=) Passed)
        |> List.head
        |> Maybe.withDefault Passed


stated : Dict String (List String) -> Engine.Report -> String -> Verdict
stated expected report name =
    case ( Dict.get name (goalsOf report), Dict.get name expected ) of
        ( Nothing, _ ) ->
            NotYet ("There is no proof called `" ++ name ++ "` in the file any more.")

        ( Just goals, Just wanted ) ->
            if goals == wanted then
                Passed

            else
                NotYet ("`" ++ name ++ "` does not state the goal asked for yet. Compare the goal it prints with the goal to reach, symbol by symbol.")

        ( Just _, Nothing ) ->
            NotYet ("The reference solution has no proof called `" ++ name ++ "`.")


proved : Dict String (List String) -> Engine.Report -> String -> Verdict
proved expected report name =
    case stated expected report name of
        NotYet problem ->
            NotYet problem

        Passed ->
            let
                open =
                    report.rows
                        |> List.filter (\row -> proofName row.name == name)
                        |> List.filter (\row -> not (isVerified row.verdict))
            in
            if List.isEmpty open then
                Passed

            else
                NotYet ("`" ++ name ++ "` states the right goal, but the prover has not accepted a proof of it yet.")


{-| The learner cannot see the goal to reach, so the answers talk about the
proof first and about the goal only when it has drifted.
-}
repaired : Dict String (List String) -> Engine.Report -> String -> Verdict
repaired expected report name =
    case List.filter (\row -> proofName row.name == name) report.rows of
        [] ->
            NotYet ("There is no proof called `" ++ name ++ "` in the file any more.")

        rows ->
            if not (List.all (.verdict >> isVerified) rows) then
                NotYet ("The prover has not accepted `" ++ name ++ "` yet. Its message says what is still wrong.")

            else if Dict.get name (goalsOf report) /= Dict.get name expected then
                NotYet ("`" ++ name ++ "` is proved, but it is no longer the claim you were given. Press Reset and change only what the task names.")

            else
                Passed


held : Engine.Report -> String -> Verdict
held report name =
    case List.filter (\row -> proofName row.name == name) report.rows of
        [] ->
            NotYet ("There is no proof called `" ++ name ++ "` in the files any more.")

        rows ->
            if List.all (.verdict >> isVerified) rows then
                Passed

            else
                NotYet ("`" ++ name ++ "` does not hold everywhere yet. Read the rows that failed.")


isVerified : Engine.Verdict -> Bool
isVerified verdict =
    case verdict of
        Verified _ ->
            True

        Unproved _ ->
            False

        Registered ->
            False
