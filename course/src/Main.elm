port module Main exposing (main)

{-| The skill tree course for elm-prove. One Elm program: the tree, the
lessons, and the prover itself, which is imported as a library and runs in the
page.
-}

import Browser
import Browser.Dom
import Browser.Events
import Course.Content as Content
import Course.Engine as Engine exposing (Verdict(..))
import Course.Figure as Figure
import Course.Icon as Icon
import Course.Lab as Lab exposing (Outcome(..))
import Course.Skill as Skill exposing (Extra(..), Lab, Pass(..), Question, SkillId)
import Course.Tree as Tree exposing (Status(..))
import Course.Types exposing (Model, Msg(..), Reply, Route(..), Theme(..))
import Course.View.Gallery
import Course.View.Home
import Course.View.Lesson
import Dict exposing (Dict)
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events
import Json.Decode as Decode
import Json.Encode as Encode
import Process
import Set exposing (Set)
import Task


port save : Encode.Value -> Cmd msg


port hashChanged : (String -> msg) -> Sub msg


main : Program Decode.Value Model Msg
main =
    Browser.element
        { init = init
        , update = update
        , view = view
        , subscriptions =
            \_ ->
                Sub.batch
                    [ hashChanged HashChanged
                    , Browser.Events.onResize (\windowWidth _ -> Resized windowWidth)
                    ]
        }



-- START


type alias Flags =
    { saved : Maybe String
    , hash : String
    , width : Int
    }


init : Decode.Value -> ( Model, Cmd Msg )
init value =
    let
        flags =
            Decode.decodeValue flagsDecoder value
                |> Result.withDefault { saved = Nothing, hash = "", width = 1280 }

        saved =
            flags.saved
                |> Maybe.andThen (Decode.decodeString savedDecoder >> Result.toMaybe)

        model =
            { route = Home
            , mastered = saved |> Maybe.map (.mastered >> Set.fromList) |> Maybe.withDefault Set.empty
            , labs = Dict.empty
            , answers = Dict.empty
            , theme =
                case saved |> Maybe.andThen .look of
                    Just "light" ->
                        Light

                    _ ->
                        Dark
            , hover = Nothing
            , width = flags.width
            , fresh = []
            , frames = Dict.empty
            }
    in
    visit flags.hash model


flagsDecoder : Decode.Decoder Flags
flagsDecoder =
    Decode.map3 Flags
        (Decode.field "saved" (Decode.nullable Decode.string))
        (Decode.field "hash" Decode.string)
        (Decode.field "width" Decode.int)


{-| The course is drawn dark, and stays dark until the reader picks the light
theme. The choice is kept under `look`. An older page kept one under `theme`,
which followed the system setting, and that one is not read any more.
-}
savedDecoder : Decode.Decoder { mastered : List String, look : Maybe String }
savedDecoder =
    Decode.map2 (\mastered look -> { mastered = mastered, look = look })
        (Decode.field "mastered" (Decode.list Decode.string))
        (Decode.maybe (Decode.field "look" Decode.string))


remember : Model -> Cmd Msg
remember model =
    save
        (Encode.object
            [ ( "mastered", Encode.list Encode.string (Set.toList model.mastered) )
            , ( "look"
              , Encode.string
                    (case model.theme of
                        Dark ->
                            "dark"

                        Light ->
                            "light"
                    )
              )
            ]
        )



-- UPDATE


update : Msg -> Model -> ( Model, Cmd Msg )
update msg model =
    case msg of
        HashChanged hash ->
            visit hash model

        Hovered id ->
            ( { model | hover = id }, Cmd.none )

        Edited id body ->
            ( model |> changeLab id (\state -> { state | body = body }), Cmd.none )

        LeftEditor id ->
            ( model, Browser.Dom.focus ("run-" ++ id) |> Task.attempt (always Ignored) )

        Requested id ->
            ( model |> changeLab id (\state -> { state | outcome = Waiting, steps = Nothing, attack = Nothing })
            , later 30 (Computed id)
            )

        Computed id ->
            compute id model

        Prepared id ->
            ( model |> changeLab id (\state -> { state | reference = Just (referenceFor id state) }), Cmd.none )

        Reset id ->
            ( model |> changeLab id (\state -> Lab.init (labNamed id) |> (\fresh -> { fresh | reference = state.reference }))
            , later 30 (Computed id)
            )

        Revealed id ->
            ( model |> changeLab id (\state -> { state | body = (labNamed id).solution, solved = True, outcome = Waiting })
            , later 30 (Computed id)
            )

        Hinted id ->
            ( model |> changeLab id (\state -> { state | hints = state.hints + 1 }), Cmd.none )

        PickedTab id tab ->
            ( model |> changeLab id (\state -> { state | tab = tab }), Cmd.none )

        PickedTarget id target ->
            ( model |> changeLab id (\state -> { state | target = target, outcome = Waiting })
            , later 30 (Computed id)
            )

        ToggledHeader id ->
            ( model |> changeLab id (\state -> { state | headerOpen = not state.headerOpen }), Cmd.none )

        AskedSteps id rowName ->
            ( model
                |> changeLab id
                    (\state ->
                        { state
                            | steps =
                                evidenceOf state (\row -> row.name == rowName)
                                    |> Maybe.map
                                        (\evidence ->
                                            ( rowName, Engine.trace state.target (Lab.files (labNamed id) (ranBody state)) evidence.certificate )
                                        )
                        }
                    )
            , Cmd.none
            )

        HidSteps id ->
            ( model |> changeLab id (\state -> { state | steps = Nothing }), Cmd.none )

        ToggledSteps id ->
            ( model |> changeLab id (\state -> { state | stepsFull = not state.stepsFull }), Cmd.none )

        Attacked id attack ->
            ( model
                |> changeLab id
                    (\state ->
                        { state
                            | attack =
                                evidenceOf state (always True)
                                    |> Maybe.map
                                        (\evidence ->
                                            ( attack
                                            , Engine.audit state.target
                                                (Lab.files (labNamed id) (ranBody state))
                                                evidence.goal
                                                (Engine.tamper attack evidence.certificate)
                                            )
                                        )
                        }
                    )
            , Cmd.none
            )

        Chose skill index choice ->
            let
                several =
                    questionAt skill index
                        |> Maybe.map (.options >> List.filter .correct >> List.length >> (<) 1)
                        |> Maybe.withDefault False

                reply =
                    Dict.get ( skill, index ) model.answers
                        |> Maybe.withDefault { picked = Set.empty, marked = False }

                updated =
                    if several then
                        { picked = toggle choice reply.picked, marked = False }

                    else
                        { picked = Set.singleton choice, marked = True }
            in
            { model | answers = Dict.insert ( skill, index ) updated model.answers }
                |> gradeQuiz skill

        Marked skill index ->
            { model
                | answers =
                    Dict.update ( skill, index )
                        (Maybe.withDefault { picked = Set.empty, marked = False } >> (\reply -> Just { reply | marked = True }))
                        model.answers
            }
                |> gradeQuiz skill

        Skipped id ->
            master id model

        Stepped figure step ->
            let
                from =
                    Dict.get figure model.frames
                        |> Maybe.map .at
                        |> Maybe.withDefault 0
            in
            ( { model | frames = Dict.insert figure { at = step, from = from } model.frames }, Cmd.none )

        Sought id ->
            ( model
            , Browser.Dom.getElement id
                |> Task.andThen (\found -> Browser.Dom.setViewport 0 (found.element.y - 56))
                |> Task.attempt (always Ignored)
            )

        ToggledTheme ->
            { model
                | theme =
                    case model.theme of
                        Dark ->
                            Light

                        Light ->
                            Dark
            }
                |> (\changed -> ( changed, remember changed ))

        Forgot ->
            { model | mastered = Set.empty, labs = Dict.empty, answers = Dict.empty, fresh = [] }
                |> (\changed -> ( changed, remember changed ))

        Resized windowWidth ->
            ( { model | width = windowWidth }, Cmd.none )

        Ignored ->
            ( model, Cmd.none )


later : Float -> Msg -> Cmd Msg
later milliseconds msg =
    Process.sleep milliseconds
        |> Task.perform (always msg)


toggle : comparable -> Set comparable -> Set comparable
toggle item set =
    if Set.member item set then
        Set.remove item set

    else
        Set.insert item set


{-| Open the page the address bar asks for. Entering a lesson starts its
automatic demos one after another, so the page paints before the prover runs.
-}
visit : String -> Model -> ( Model, Cmd Msg )
visit hash model =
    case Tree.fromSlug (String.dropLeft 1 hash) of
        Nothing ->
            if hash == "#every-picture" then
                ( { model | route = Gallery, hover = Nothing, frames = settled model.frames }, toTop )

            else
                ( { model | route = Home, hover = Nothing, frames = settled model.frames }, toTop )

        Just id ->
            let
                sessions =
                    Content.labs id

                starts =
                    sessions
                        |> List.filter (\lab -> lab.auto && (labState model lab.id).outcome == Idle)
                        |> List.indexedMap (\index lab -> later (toFloat (60 + 50 * index)) (Computed lab.id))

                references =
                    sessions
                        |> List.filter (\lab -> lab.pass /= Explore && (labState model lab.id).reference == Nothing)
                        |> List.indexedMap (\index lab -> later (toFloat (20 + 10 * index)) (Prepared lab.id))
            in
            ( { model | route = Lesson id, hover = Nothing, fresh = [], frames = settled model.frames }
            , Cmd.batch (toTop :: references ++ starts)
            )


{-| A figure keeps the frame it was left on. Coming back to it is not a step,
so nothing in it counts as new.
-}
settled : Dict String Figure.Step -> Dict String Figure.Step
settled =
    Dict.map (\_ step -> { step | from = step.at })


toTop : Cmd Msg
toTop =
    Browser.Dom.setViewport 0 0
        |> Task.perform (always Ignored)



-- LABS


labIndex : Dict String ( SkillId, Lab )
labIndex =
    Tree.all
        |> List.concatMap (\id -> Content.labs id |> List.map (\lab -> ( lab.id, ( id, lab ) )))
        |> Dict.fromList


labNamed : String -> Lab
labNamed id =
    Dict.get id labIndex
        |> Maybe.map Tuple.second
        |> Maybe.withDefault
            { id = id
            , task = ""
            , context = []
            , path = "proofs/Lesson.elm"
            , header = ""
            , body = ""
            , solution = ""
            , pass = Explore
            , expect = []
            , auto = False
            , extras = []
            , hints = []
            }


labState : Model -> String -> Lab.State
labState model id =
    Dict.get id model.labs
        |> Maybe.withDefault (Lab.init (labNamed id))


changeLab : String -> (Lab.State -> Lab.State) -> Model -> Model
changeLab id change model =
    { model | labs = Dict.insert id (change (labState model id)) model.labs }


referenceFor : String -> Lab.State -> Dict String (List String)
referenceFor id state =
    case state.reference of
        Just known ->
            known

        Nothing ->
            Lab.reference (labNamed id)


ranBody : Lab.State -> String
ranBody state =
    case state.outcome of
        Ran body _ ->
            body

        _ ->
            state.body


evidenceOf : Lab.State -> (Engine.Row -> Bool) -> Maybe Engine.Evidence
evidenceOf state wanted =
    case state.outcome of
        Ran _ report ->
            report.rows
                |> List.filter wanted
                |> List.filterMap
                    (\row ->
                        case row.verdict of
                            Verified evidence ->
                                Just evidence

                            _ ->
                                Nothing
                    )
                |> List.head

        _ ->
            Nothing


{-| Run the real prover on what is in the editor, and master the skill if
this session is its check and the task is done.
-}
compute : String -> Model -> ( Model, Cmd Msg )
compute id model =
    let
        lab =
            labNamed id

        state =
            labState model id

        report =
            Engine.run state.target (Lab.files lab state.body)

        expected =
            referenceFor id state

        opened =
            if List.member ShowKernelSteps lab.extras then
                report.rows
                    |> List.filterMap
                        (\row ->
                            case row.verdict of
                                Verified evidence ->
                                    Just ( row.name, Engine.trace state.target (Lab.files lab state.body) evidence.certificate )

                                _ ->
                                    Nothing
                        )
                    |> List.head

            else
                Nothing

        ran =
            model
                |> changeLab id
                    (\current ->
                        { current
                            | outcome = Ran state.body report
                            , reference = Just expected
                            , steps = opened
                            , attack = Nothing
                        }
                    )

        owner =
            Dict.get id labIndex
                |> Maybe.map Tuple.first
                |> Maybe.andThen
                    (\skill ->
                        if Maybe.map .id (Skill.labOf (Content.lesson skill).check) == Just id then
                            Just skill

                        else
                            Nothing
                    )
    in
    case owner of
        Just skill ->
            settle skill ran

        Nothing ->
            ( ran, Cmd.none )


{-| Master the skill once every part of its check is done: the live proof,
the questions, or both.
-}
settle : SkillId -> Model -> ( Model, Cmd Msg )
settle id model =
    let
        check =
            (Content.lesson id).check

        proved =
            Skill.labOf check
                |> Maybe.map (taskDone model)
                |> Maybe.withDefault True

        answered =
            Skill.questionsOf check
                |> List.indexedMap (\index item -> rightlyAnswered item (Dict.get ( Tree.slug id, index ) model.answers))
                |> List.all identity
    in
    if proved && answered then
        master id model

    else
        ( model, Cmd.none )


{-| Whether the last run of a session did what its task asks.
-}
taskDone : Model -> Lab -> Bool
taskDone model lab =
    let
        state =
            labState model lab.id
    in
    case state.outcome of
        Ran body report ->
            Lab.judge lab (referenceFor lab.id state) body report == Just Lab.Passed

        _ ->
            False



-- QUESTIONS


questionAt : String -> Int -> Maybe Question
questionAt skill index =
    Tree.fromSlug skill
        |> Maybe.andThen
            (\id ->
                (Content.lesson id).check
                    |> Skill.questionsOf
                    |> List.drop index
                    |> List.head
            )


gradeQuiz : String -> Model -> ( Model, Cmd Msg )
gradeQuiz skill model =
    case Tree.fromSlug skill of
        Nothing ->
            ( model, Cmd.none )

        Just id ->
            settle id model


rightlyAnswered : Question -> Maybe Reply -> Bool
rightlyAnswered item reply =
    case reply of
        Nothing ->
            False

        Just given ->
            given.marked
                && (item.options
                        |> List.indexedMap (\index choice -> choice.correct == Set.member index given.picked)
                        |> List.all identity
                   )


master : SkillId -> Model -> ( Model, Cmd Msg )
master id model =
    if Set.member (Tree.slug id) model.mastered then
        ( model, Cmd.none )

    else
        let
            mastered =
                Set.insert (Tree.slug id) model.mastered

            fresh =
                Tree.all
                    |> List.filter (\other -> Tree.status mastered other == Ready && Tree.status model.mastered other /= Ready)

            changed =
                { model | mastered = mastered, fresh = fresh }
        in
        ( changed, remember changed )



-- VIEW


view : Model -> Html Msg
view model =
    Html.div
        [ Attr.class "app"
        , Attr.attribute "data-theme"
            (case model.theme of
                Dark ->
                    "dark"

                Light ->
                    "light"
            )
        ]
        [ bar model
        , Html.main_ []
            [ case model.route of
                Home ->
                    Course.View.Home.view model

                Lesson id ->
                    Course.View.Lesson.view model id

                Gallery ->
                    Course.View.Gallery.view
            ]
        ]


bar : Model -> Html Msg
bar model =
    let
        done =
            Set.size model.mastered

        total =
            List.length Tree.all
    in
    Html.header [ Attr.class "bar" ]
        [ Html.div [ Attr.class "bar-inner" ]
            [ Html.a [ Attr.class "brand", Attr.href "#" ]
                [ Icon.logo
                , Html.span [ Attr.class "brand-name" ] [ Html.text "elm-prove" ]
                , Html.span [ Attr.class "brand-what" ] [ Html.text "Formal verification skill tree" ]
                ]
            , Html.div [ Attr.class "progress", Attr.title (String.fromInt done ++ " of " ++ String.fromInt total ++ " skills mastered") ]
                [ Html.div [ Attr.class "progress-track" ]
                    [ Html.div [ Attr.class "progress-fill", Attr.style "width" (String.fromFloat (100 * toFloat done / toFloat total) ++ "%") ] [] ]
                , Html.span [ Attr.class "progress-count" ] [ Html.text (String.fromInt done ++ " / " ++ String.fromInt total) ]
                ]
            , themeToggle model.theme
            ]
        ]


{-| The button shows the theme it switches to.
-}
themeToggle : Theme -> Html Msg
themeToggle theme =
    let
        ( icon, says ) =
            case theme of
                Dark ->
                    ( Icon.sun, "Switch to the light theme" )

                Light ->
                    ( Icon.moon, "Switch to the dark theme" )
    in
    Html.button
        [ Attr.class "button theme-toggle"
        , Attr.title says
        , Attr.attribute "aria-label" says
        , Events.onClick ToggledTheme
        ]
        [ icon ]
