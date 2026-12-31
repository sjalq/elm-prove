module Workshop.Proof exposing
    ( Buffer
    , Job(..)
    , Outcome
    , Report
    , Row
    , Stage(..)
    , buffer
    , decoder
    , files
    , getLab
    , key
    , patch
    , popDefinition
    , preset
    , run
    , stopped
    )

{-| The Elm UI builds each request. The same Prover.Main as the CLI runs
in an interruptible browser worker. Chained experiments use the actual
answer from the previous check, including its certificate for replay.
-}

import Dict exposing (Dict)
import Json.Decode as D
import Json.Encode as E
import Workshop.Content exposing (Challenge, Lab)
import Workshop.Labs as Labs


type Job
    = CompareUndo
    | CompareTactics
    | Repair String
    | CheckLab Int Bool
    | Solve Int String


type Stage
    = Request E.Value (Report -> Stage)
    | Done Outcome


type alias Buffer =
    { preset : Int, code : String, target : String }


type alias Outcome =
    { ok : Bool, title : String, message : String, details : List ( String, Report ) }


type alias Report =
    { ok : Bool, status : String, errors : List String, rows : List Row }


type alias Row =
    { name : String
    , goal : String
    , message : String
    , passed : Bool
    , nodes : Int
    , steps : Int
    , certificate : Maybe D.Value
    }


decoder : D.Decoder Report
decoder =
    let
        row =
            D.map7 Row
                (D.map2 (\mod name -> mod ++ "." ++ name) (D.field "moduleName" D.string) (D.field "name" D.string))
                (D.field "goal" D.string)
                (D.field "message" D.string)
                (D.field "passed" D.bool)
                (D.field "nodeCount" D.int)
                (D.field "specStepCount" D.int)
                (D.maybe (D.field "certificate" D.value))
    in
    D.map4 Report (D.field "ok" D.bool) (D.field "status" D.string) (D.field "errors" (D.list D.string)) (D.field "results" (D.list row))


key : Job -> String
key job =
    case job of
        CompareUndo ->
            "undo"

        CompareTactics ->
            "attempts"

        Repair _ ->
            "repair"

        CheckLab id _ ->
            "lab" ++ String.fromInt id

        Solve id _ ->
            "solve" ++ String.fromInt id


preset : Int -> Lab -> Buffer
preset mode lab =
    if lab.id == 32 then
        Buffer mode
            lab.code
            (if mode == 1 then
                "js"

             else if mode == 2 then
                "eco-native"

             else
                "exact"
            )

    else if lab.id == 42 && mode == 2 then
        Buffer mode (String.replace "refl" "todo" lab.code) "exact"

    else if mode == 1 then
        Buffer mode (Maybe.map .code lab.variant |> Maybe.withDefault lab.code) "exact"

    else
        Buffer 0 lab.code "exact"


buffer : Dict Int Buffer -> Lab -> Buffer
buffer buffers lab =
    Dict.get lab.id buffers |> Maybe.withDefault (preset 0 lab)


getLab : Int -> Dict Int Buffer -> Maybe ( Lab, Buffer )
getLab id buffers =
    Labs.get id |> Maybe.map (\lab -> ( lab, buffer buffers lab ))


type alias File =
    ( String, String )


files : Lab -> Buffer -> List File
files lab draft =
    let
        source name =
            let
                code =
                    Labs.program name

                start =
                    "safeStart op ="
            in
            if lab.id == 24 && draft.preset == 1 && name == "OperationLedger" then
                (String.split start code |> List.head |> Maybe.withDefault "") ++ start ++ "\n    startOperation op\n"

            else
                code
    in
    List.map (\name -> ( "src/" ++ name ++ ".elm", source name )) lab.modules


proofFiles : List File -> String -> String -> List File
proofFiles sources header code =
    sources ++ [ ( "proofs/Lesson.elm", header ++ code ++ "\n" ) ]


payload : String -> List File -> List ( String, E.Value )
payload target sources =
    let
        file ( path, content ) =
            E.object [ ( "path", E.string path ), ( "content", E.string content ) ]
    in
    [ ( "target", E.string target ), ( "requireSpec", E.bool True ), ( "files", E.list file sources ) ]


check : String -> List File -> (Report -> Stage) -> Stage
check target sources =
    Request (E.object (( "command", E.string "check" ) :: ( "includeCertificates", E.bool True ) :: payload target sources))


replay : List File -> Report -> (Report -> Stage) -> Stage
replay sources original =
    let
        certificate row =
            row.certificate |> Maybe.map (\data -> E.object [ ( "name", E.string row.name ), ( "certificate", data ) ])

        certs =
            List.filterMap certificate original.rows
    in
    Request (E.object (( "command", E.string "replay" ) :: ( "certificates", E.list identity certs ) :: payload "exact" sources))


stopped : String -> Outcome
stopped message =
    Outcome False "Check interrupted" message []


errorText : Report -> String
errorText report =
    let
        problems =
            report.errors ++ (report.rows |> List.filter (not << .passed) |> List.map .message)
    in
    if report.status == "error" then
        List.head problems |> Maybe.withDefault "The checker couldn’t read the Elm code. Open the output below."

    else
        "There’s a step left to justify. Compare the two expressions in the prover output. A failed attempt alone can’t tell us whether the claim is false."


patch : String -> String
patch line =
    String.replace "Just ( x, Empty )" line Labs.broken


popDefinition : String -> String
popDefinition source =
    source
        |> String.split "pop s ="
        |> List.drop 1
        |> List.head
        |> Maybe.withDefault ""
        |> String.split "\n\n\npeek :"
        |> List.head
        |> Maybe.withDefault ""
        |> String.trimRight
        |> (++) "pop s ="


historyCheck : String -> Bool -> String -> (Report -> Stage) -> Stage
historyCheck implementation titleOnly code =
    let
        stack =
            ( "src/Stack.elm", implementation )

        sources =
            if titleOnly then
                [ stack, ( "src/Screen.elm", Labs.screen ) ]

            else
                [ stack ]

        header =
            if titleOnly then
                Labs.weakHeader

            else
                Labs.header
    in
    check "exact" (proofFiles sources header code)


compareUndo : Stage
compareUndo =
    let
        original =
            Labs.program "Stack"

        broken =
            Labs.broken

        steps =
            [ ( original, True, Labs.weak )
            , ( broken, True, Labs.weak )
            , ( original, False, Labs.code )
            , ( broken, False, Labs.code )
            , ( broken, False, Labs.counter )
            ]

        advance remaining done =
            case remaining of
                ( moduleText, simple, body ) :: rest ->
                    historyCheck moduleText simple body (\answer -> advance rest (answer :: done))

                [] ->
                    case List.reverse done of
                        [ a, b, c, d, e ] ->
                            let
                                all =
                                    List.map2 Tuple.pair
                                        [ "Original, title only", "Changed, title only", "Original, title and history", "Changed, title and history", "Changed, specific failing input" ]
                                        [ a, b, c, d, e ]
                            in
                            if a.ok && b.ok && c.ok && d.status == "unproved" && e.ok then
                                Done (Outcome True "Which claims hold for every history?" "Both restore Draft. Only the original leaves Idea for the second click." all)

                            else
                                Done (Outcome False "Unexpected result" "Compare the individual results below before drawing a conclusion." all)

                        _ ->
                            Done (stopped "The comparison didn’t finish.")
    in
    advance steps []


repair : String -> Stage
repair input =
    let
        line =
            String.trim input

        explain report =
            case line |> String.words |> String.join "" of
                "Just(x,Empty)" ->
                    "The first click still throws Idea away. Which name in the Push pattern holds the titles below Draft?"

                "Just(x,s)" ->
                    "Here s includes Draft. Returning the whole stack would bring Draft back a second time. Return only what’s underneath it."

                _ ->
                    if report.status == "unproved" then
                        "Try Draft above Idea. The first slot must contain Draft. The second needs to keep the stack with Idea."

                    else
                        "The pattern gives you a title named x and a stack named rest. Return a pair inside Just."
    in
    if String.isEmpty line || List.any (\s -> String.contains s line) [ "\n", "\u{000D}", "--", "{-" ] then
        Done (Outcome False "Enter one Elm expression" "Only the last line of the nonempty branch is editable." [])

    else
        historyCheck (patch line)
            False
            Labs.code
            (\report ->
                let
                    ok =
                        report.ok && List.map .name report.rows == [ "Lesson.roundTrip" ] && List.all .passed report.rows

                    message =
                        if ok then
                            "The next Undo can still restore Idea. This proof works for every older history, including the empty one."

                        else
                            explain report
                in
                Done
                    (Outcome ok
                        (if ok then
                            "Your fix preserves the earlier edits"

                         else
                            "The proof didn’t go through"
                        )
                        message
                        [ ( "Prover output", report ) ]
                    )
            )


checkBuffer : Lab -> Buffer -> Bool -> Stage
checkBuffer lab draft fromSave =
    let
        sources =
            proofFiles (files lab draft) lab.header draft.code

        explain report =
            if fromSave then
                if report.ok then
                    "Yesterday’s proof still works for this goal. The suggested steps didn’t have to run."

                else
                    "The saved proof didn’t establish the current goal. Check the statement and the code it depends on."

            else if (preset draft.preset lab).code /= draft.code then
                if report.ok then
                    "The checker accepted the statement you wrote."

                else
                    errorText report

            else if lab.id == 32 && draft.target == "js" then
                "The original number can be so large that the intermediate sum loses a unit in JavaScript."

            else if lab.id == 32 && draft.target == "eco-native" then
                "Adding and subtracting two undo each other even across the wrap boundary."

            else if lab.id == 42 && draft.preset == 2 then
                "No new steps are supplied. Try replaying the original proof."

            else if draft.preset == 1 then
                lab.variant |> Maybe.map .response |> Maybe.withDefault (errorText report)

            else if report.ok then
                lab.verified

            else if lab.id == 5 then
                "Try saving Draft above Idea. After removing Draft, Idea should still be there."

            else
                errorText report

        finish report =
            let
                title =
                    case ( fromSave, report.ok ) of
                        ( True, True ) ->
                            "Replay checked"

                        ( True, False ) ->
                            "Replay rejected"

                        ( False, True ) ->
                            "Proof checked"

                        ( False, False ) ->
                            "Still open"
            in
            Done (Outcome report.ok title (explain report) [ ( "Prover output", report ) ])
    in
    if fromSave then
        check "exact"
            (proofFiles (files lab (preset 0 lab)) lab.header lab.code)
            (\prior ->
                if prior.ok then
                    replay sources prior finish

                else
                    Done (stopped (errorText prior))
            )

    else
        check draft.target sources finish


{-| Compare the actual certificate goals, not just the text of the answer.
Alternative proofs are allowed. Proving a different goal cannot earn credit.
-}
goals : Report -> List ( String, String )
goals report =
    let
        goal row =
            row.certificate
                |> Maybe.andThen (D.decodeValue (D.field "goal" D.value) >> Result.toMaybe)
                |> Maybe.map (\value -> ( row.name, E.encode 0 value ))
    in
    List.filterMap goal report.rows


solve : Lab -> Challenge -> String -> Stage
solve lab task input =
    let
        source entry =
            task.code |> String.replace "§" entry |> proofFiles (files lab (preset 0 lab)) task.header

        finish expected report =
            let
                ok =
                    report.ok && not (List.isEmpty (goals expected)) && goals expected == goals report

                message =
                    if ok then
                        task.success

                    else if report.ok then
                        "That proves a different statement. Keep the original goal and change only the proof step."

                    else if lab.id == 19 && String.trim input == "auto" then
                        "Which stack gets shorter each time you open append?"

                    else
                        errorText report
            in
            Done
                (Outcome ok
                    (if ok then
                        "Proof checked"

                     else
                        "Try another step"
                    )
                    message
                    [ ( "Prover output", report ) ]
                )
    in
    check "exact"
        (source task.solution)
        (\reference ->
            if reference.ok then
                check "exact" (source (String.trim input)) (finish reference)

            else
                Done (stopped "The reference proof didn’t check. Your answer hasn’t been graded.")
        )


run : Dict Int Buffer -> Job -> Stage
run buffers job =
    case job of
        CompareUndo ->
            compareUndo

        Repair input ->
            repair input

        CompareTactics ->
            let
                attempt steps =
                    historyCheck (Labs.program "Stack") False (String.replace "refl" steps Labs.code)

                finish first second =
                    let
                        ok =
                            first.status == "unproved" && second.ok && List.map .goal first.rows == List.map .goal second.rows

                        explanation =
                            if ok then
                                "Both attempts asked the same question. With zero steps the calls stayed closed. With `refl` the checker worked out both calls and finished the proof."

                            else
                                "Look at the exact goals in the output before comparing results."
                    in
                    Done (Outcome ok "One claim, two attempts" explanation [ ( "compute 0", first ), ( "refl", second ) ])
            in
            attempt "(compute 0)" (\first -> attempt "refl" (finish first))

        CheckLab id replaying ->
            case getLab id buffers of
                Just ( lab, draft ) ->
                    checkBuffer lab draft replaying

                Nothing ->
                    Done (stopped "Unknown lab.")

        Solve id input ->
            case Labs.get id |> Maybe.andThen (\lab -> Maybe.map (Tuple.pair lab) lab.challenge) of
                Just ( lab, task ) ->
                    solve lab task input

                Nothing ->
                    Done (stopped "Unknown exercise.")
