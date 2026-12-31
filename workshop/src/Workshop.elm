port module Workshop exposing (main)

{-| Browser app. The bridge in public/browser.js handles the address bar of
a local file, device storage, DOM focus and the worker running Prover.Main.
-}

import Browser
import Browser.Events
import Course.Inline as Inline
import Dict
import File
import File.Download
import File.Select
import Json.Decode as D
import Json.Encode as E
import Random
import Task
import Workshop.Catalogue as Catalogue
import Workshop.Progress as Progress exposing (Progress)
import Workshop.Proof as Proof exposing (Job(..), Stage(..))
import Workshop.State as State exposing (Dialog(..), Example, Flags, Mode(..), Model, Msg(..), Page(..), Round, current)
import Workshop.View as View


port store : E.Value -> Cmd msg


port storageError : (() -> msg) -> Sub msg


port addressChanged : (String -> msg) -> Sub msg


port check : { token : Int, request : E.Value } -> Cmd msg


port checked : ({ token : Int, report : D.Value, error : String } -> msg) -> Sub msg


port stop : () -> Cmd msg


port display : { url : String, part : String, title : String, night : Bool, dialog : Bool, menu : Bool } -> Cmd msg


port focus : String -> Cmd msg


main : Program Flags Model Msg
main =
    Browser.element
        { init = init
        , update = update
        , subscriptions = subscriptions
        , view = View.view
        }


init : Flags -> ( Model, Cmd Msg )
init flags =
    let
        model =
            State.initial flags

        protect =
            flags.saved /= "" && Result.toMaybe (Progress.parse flags.dark flags.saved) == Nothing

        first =
            if protect then
                { model | storage = False }

            else
                model
    in
    ( first
    , Cmd.batch
        [ present False True first
        , if protect then
            Cmd.none

          else
            persist first
        ]
    )


shortcuts : D.Decoder Msg
shortcuts =
    let
        key name tag ctrl alt meta =
            if name == "Escape" then
                D.succeed Escape

            else if name == "/" && not (ctrl || alt || meta || List.member tag [ "INPUT", "TEXTAREA", "SELECT" ]) then
                D.succeed (Open (Search ""))

            else
                D.fail "No shortcut"
    in
    D.map5 key (D.field "key" D.string) (D.at [ "target", "tagName" ] D.string) (D.field "ctrlKey" D.bool) (D.field "altKey" D.bool) (D.field "metaKey" D.bool)
        |> D.andThen identity


subscriptions : Model -> Sub Msg
subscriptions _ =
    Sub.batch [ addressChanged Address, storageError StorageError, checked Checked, Browser.Events.onResize Resize, Browser.Events.onKeyDown shortcuts ]


present : Bool -> Bool -> Model -> Cmd Msg
present push move model =
    let
        ( title, part ) =
            case model.route of
                Tree id _ ->
                    ( if id == 0 then
                        "Skill tree"

                      else
                        (Catalogue.get id).title
                    , "top"
                    )

                Learn id anchor ->
                    ( (Catalogue.get id).heading
                    , if List.member anchor [ "", "check", "lab" ] then
                        "top"

                      else
                        anchor
                    )
    in
    display
        { url =
            if push then
                State.hash model.route

            else
                ""
        , part =
            if move then
                part

            else
                ""
        , title = Inline.plain title ++ " · Proofs in Elm"
        , night = model.progress.night
        , dialog = model.dialog /= Closed
        , menu = model.menu
        }


persist : Model -> Cmd Msg
persist model =
    if model.storage then
        store (Progress.encode model.progress)

    else
        Cmd.none


save : Model -> Progress -> List (Cmd Msg) -> ( Model, Cmd Msg )
save model progress commands =
    let
        updated =
            { model | progress = progress, earned = Progress.earned progress }
    in
    ( updated, Cmd.batch (persist updated :: commands) )


navigate : Bool -> Page -> Model -> ( Model, Cmd Msg )
navigate push page model =
    let
        moved =
            State.routeTo page model
    in
    ( moved, Cmd.batch [ present push True moved, persist moved, cancel model ] )


show : Dialog -> Model -> ( Model, Cmd Msg )
show dialog model =
    let
        next =
            { model | dialog = dialog, menu = False }

        command =
            case ( model.dialog, dialog ) of
                ( Search _, Search _ ) ->
                    Cmd.none

                _ ->
                    present False False next
    in
    ( next, command )


menu : Bool -> Model -> ( Model, Cmd Msg )
menu opened model =
    let
        next =
            { model | menu = opened }
    in
    ( next, present False False next )


change : (Example -> Example) -> Model -> ( Model, Cmd Msg )
change adjust model =
    let
        n =
            (current model).number

        value =
            adjust (State.example n model)
    in
    ( { model | examples = Dict.insert n value model.examples }, Cmd.none )


cancel : Model -> Cmd Msg
cancel model =
    case model.pending of
        Just _ ->
            stop ()

        Nothing ->
            Cmd.none


advance : Job -> Proof.Stage -> Model -> ( Model, Cmd Msg )
advance job stage model =
    let
        name =
            Proof.key job
    in
    case stage of
        Request request accept ->
            let
                token =
                    model.serial + 1
            in
            ( { model | serial = token, pending = Just { token = token, job = job, accept = accept }, outcomes = Dict.remove name model.outcomes }
            , check { token = token, request = request }
            )

        Done outcome ->
            let
                next =
                    { model | pending = Nothing, outcomes = Dict.insert name outcome model.outcomes }

                reveal =
                    focus ("report-" ++ name)

                item =
                    current model
            in
            case job of
                Solve id input ->
                    if outcome.ok && item.challenge == Just id then
                        save next (Progress.edit item (\r -> { r | solved = True, entry = input }) model.progress) [ reveal ]

                    else
                        ( next, reveal )

                _ ->
                    ( next, reveal )


receive : { token : Int, report : D.Value, error : String } -> Model -> ( Model, Cmd Msg )
receive reply model =
    case model.pending of
        Just pending ->
            if reply.token /= pending.token then
                ( model, Cmd.none )

            else if reply.error /= "" then
                advance pending.job (Done (Proof.stopped reply.error)) model

            else
                case D.decodeValue Proof.decoder reply.report of
                    Ok report ->
                        advance pending.job (pending.accept report) model

                    Err error ->
                        advance pending.job (Done (Proof.stopped (D.errorToString error))) model

        Nothing ->
            ( model, Cmd.none )


editBuffer : Int -> (Proof.Buffer -> Proof.Buffer) -> Model -> ( Model, Cmd Msg )
editBuffer id updateBuffer model =
    case Proof.getLab id model.buffers of
        Nothing ->
            ( model, Cmd.none )

        Just ( _, draft ) ->
            ( { model | buffers = Dict.insert id (updateBuffer draft) model.buffers, outcomes = Dict.remove (Proof.key (CheckLab id False)) model.outcomes }, Cmd.none )


review : Bool -> Model -> ( Model, Cmd Msg )
review includeAll model =
    let
        eligible =
            List.filter (\item -> includeAll || Progress.complete item model.progress) Catalogue.all

        weight item =
            case Dict.get item.slug model.progress.review of
                Just score ->
                    if score < 0 then
                        0

                    else
                        3

                _ ->
                    if Progress.status item model.progress == Progress.WithHelp then
                        1

                    else
                        2

        ( entropy, seed ) =
            Random.step (Random.list (List.length eligible) (Random.int 0 Random.maxInt)) (Random.initialSeed model.seed)

        ( next, _ ) =
            Random.step (Random.int 1 Random.maxInt) seed

        queue =
            List.map2 (\item value -> ( ( weight item, value ), item.number )) eligible entropy
                |> List.sortBy Tuple.first
                |> List.map Tuple.second
                |> List.take 5
    in
    show (Practice (Round queue 0 includeAll Nothing [])) { model | seed = next }


answerReview : Bool -> Model -> ( Model, Cmd Msg )
answerReview right model =
    case model.dialog of
        Practice session ->
            case ( session.answer, List.drop session.index session.ids |> List.head ) of
                ( Nothing, Just n ) ->
                    let
                        p =
                            model.progress

                        next =
                            { session
                                | answer = Just right
                                , missed =
                                    if right then
                                        session.missed

                                    else
                                        n :: session.missed
                            }
                    in
                    save { model | dialog = Practice next }
                        { p
                            | review =
                                Dict.insert (Catalogue.get n).slug
                                    (if right then
                                        1

                                     else
                                        -1
                                    )
                                    p.review
                        }
                        [ focus "feedback-mixed" ]

                _ ->
                    ( model, Cmd.none )

        _ ->
            ( model, Cmd.none )


update : Msg -> Model -> ( Model, Cmd Msg )
update msg model =
    let
        item =
            current model

        p =
            model.progress

        record =
            Progress.forLesson item p

        same =
            ( model, Cmd.none )

        only next =
            ( next, Cmd.none )
    in
    case msg of
        Address url ->
            navigate False (State.page url) model

        Go page ->
            navigate True page model

        StudyPath target n ->
            navigate True (Learn n "") { model | progress = { p | branch = target } }

        Jump key ->
            ( model, focus key )

        Resize width _ ->
            let
                next =
                    { model | width = width }
            in
            if width > 900 && model.menu then
                menu False next

            else
                only next

        Menu open ->
            menu open model

        Open dialog ->
            show dialog model

        Escape ->
            if model.dialog /= Closed then
                show Closed model

            else if model.menu then
                menu False model

            else
                same

        Night ->
            let
                next =
                    { model | progress = { p | night = not p.night } }
            in
            ( next, Cmd.batch [ persist next, present False False next ] )

        Export ->
            ( model, File.Download.string "elm-prove-progress.json" "application/json" (Progress.encode p |> E.encode 2) )

        Import ->
            ( model, File.Select.file [ "application/json", ".json" ] Picked )

        Picked file ->
            ( model, File.toString file |> Task.perform Loaded )

        Loaded contents ->
            case Progress.parse p.night contents of
                Err problem ->
                    show (About problem) model

                Ok loaded ->
                    let
                        progress =
                            Progress.merge loaded p

                        merged =
                            { model | dialog = About "Progress merged. Your previously completed skills are still here.", guide = Nothing, solo = Nothing, entry = (Progress.forLesson item progress).entry }
                    in
                    save merged progress [ present False False merged ]

        Clear ->
            let
                start =
                    State.initial (Flags "#tree" p.night "" True model.width model.seed)

                next =
                    { start | serial = model.serial }
            in
            ( next, Cmd.batch [ cancel model, present True True next, persist next ] )

        StorageError _ ->
            only { model | storage = False }

        EnterNode target ->
            only { model | hover = target }

        UndoClicks n ->
            only { model | clicks = clamp 0 2 n }

        SetChoice choice ->
            change (\v -> { v | choice = choice, step = 0 }) model

        SetStatus status ->
            change (\v -> { v | status = status, step = 0 }) model

        SetEvent event ->
            change (\v -> { v | event = event, step = 0 }) model

        SetSymbol i ->
            change (\v -> { v | symbol = i }) model

        PickStep i ->
            change (\v -> { v | step = max 0 i }) model

        Answer mode right ->
            case mode of
                Guided ->
                    if record.guided then
                        same

                    else
                        save { model | guide = Just right } (Progress.edit item (\r -> { r | guided = right }) p) [ focus "feedback-guide" ]

                Independent ->
                    if record.checked then
                        same

                    else
                        save { model | solo = Just right } (Progress.edit item (\r -> { r | checked = right, aided = r.aided || not right }) p) [ focus "feedback-solo" ]

                Mixed ->
                    answerReview right model

        PracticeRound includeAll ->
            review includeAll model

        NextReview ->
            case model.dialog of
                Practice session ->
                    show (Practice { session | index = session.index + 1, answer = Nothing }) model

                _ ->
                    same

        EditLab id source ->
            editBuffer id (\b -> { b | code = source }) model

        Preset id preset ->
            case Proof.getLab id model.buffers of
                Just ( lab, _ ) ->
                    editBuffer id (always (Proof.preset preset lab)) model

                Nothing ->
                    same

        Enter entry ->
            only { model | entry = entry, outcomes = Dict.remove (Proof.key (Solve (Maybe.withDefault 0 item.challenge) entry)) model.outcomes }

        Clue ->
            save { model | clue = model.clue + 1 } (Progress.edit item (\r -> { r | taskHint = r.taskHint || not r.solved }) p) []

        RepairLine line ->
            only { model | repair = line, outcomes = Dict.remove "repair" model.outcomes }

        Run job ->
            case model.pending of
                Just _ ->
                    same

                Nothing ->
                    advance job (Proof.run model.buffers job) model

        Cancel ->
            case model.pending of
                Nothing ->
                    same

                Just _ ->
                    ( { model | pending = Nothing }, stop () )

        Checked reply ->
            receive reply model
