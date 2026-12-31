module Course.View.Lab exposing (view)

{-| One live prover session on the page: the files, the editor, the buttons
and whatever the prover answered.
-}

import Course.Engine as Engine exposing (Attack(..), Audit(..), Kind(..), Verdict(..))
import Course.Lab as Lab exposing (Outcome(..))
import Course.Skill exposing (Extra(..), Lab, Pass(..))
import Course.Types exposing (Msg(..))
import Course.View.Code as Code
import Dict
import Html exposing (Html)
import Html.Attributes as Attr
import Html.Events as Events


view : Lab.State -> Lab -> Html Msg
view state lab =
    Html.section [ Attr.class "lab" ]
        [ taskView state lab
        , tabs state lab
        , pane state lab
        , actions state lab
        , answer state lab
        ]


taskView : Lab.State -> Lab -> Html Msg
taskView state lab =
    if String.isEmpty lab.task then
        Html.text ""

    else
        Html.div [ Attr.class "lab-task" ]
            (Html.p [] (Code.prose lab.task) :: target state lab)


{-| The goal the prover has to print for the task to count, taken from the
reference solution.
-}
target : Lab.State -> Lab -> List (Html Msg)
target state lab =
    let
        ( names, label ) =
            case lab.pass of
                Explore ->
                    ( [], "" )

                StateGoal wanted ->
                    ( wanted, "You have it when the prover reads your claim back as exactly this:" )

                ProveGoal wanted ->
                    ( wanted, proving )

                ProveByHand wanted _ ->
                    ( wanted, proving )

                ProveUsing wanted _ ->
                    ( wanted, proving )

                Repair _ ->
                    ( [], "" )

                Terminates _ ->
                    ( [], "" )

                Holds _ ->
                    ( [], "" )

        proving =
            "You have it when the prover shows exactly this goal as Verified:"

        goals =
            names
                |> List.concatMap (\name -> state.reference |> Maybe.andThen (Dict.get name) |> Maybe.withDefault [])
    in
    if List.isEmpty goals then
        []

    else if List.member GoalOnRequest lab.extras then
        [ Html.details [ Attr.class "lab-target-fold" ]
            [ Html.summary [] [ Html.text "Not sure how to word it? Show the goal to reach." ]
            , Html.p [ Attr.class "lab-target-label" ] [ Html.text label ]
            , Html.div [ Attr.class "lab-target" ] (List.map Code.output goals)
            ]
        ]

    else
        [ Html.p [ Attr.class "lab-target-label" ] [ Html.text label ]
        , Html.div [ Attr.class "lab-target" ] (List.map Code.output goals)
        ]


tabs : Lab.State -> Lab -> Html Msg
tabs state lab =
    if List.isEmpty lab.context then
        Html.text ""

    else
        Html.div [ Attr.class "lab-tabs", Attr.attribute "role" "tablist" ]
            ((lab.path :: List.map .path lab.context)
                |> List.indexedMap
                    (\index path ->
                        Html.button
                            [ Attr.classList [ ( "lab-tab", True ), ( "lab-tab-on", index == state.tab ) ]
                            , Attr.attribute "role" "tab"
                            , Events.onClick (PickedTab lab.id index)
                            ]
                            [ Html.text (fileName path)
                            , Html.span [ Attr.class "lab-tab-note" ]
                                [ Html.text
                                    (if index == 0 then
                                        "you edit this"

                                     else
                                        "read only"
                                    )
                                ]
                            ]
                    )
            )


fileName : String -> String
fileName path =
    path
        |> String.split "/"
        |> List.reverse
        |> List.head
        |> Maybe.withDefault path


pane : Lab.State -> Lab -> Html Msg
pane state lab =
    case List.drop (state.tab - 1) lab.context |> List.head of
        Just file ->
            if state.tab == 0 then
                mine state lab

            else
                Html.div [ Attr.class "lab-pane lab-readonly" ] [ Code.block file.content ]

        Nothing ->
            mine state lab


mine : Lab.State -> Lab -> Html Msg
mine state lab =
    Html.div [ Attr.class "lab-pane" ]
        [ Html.button
            [ Attr.class "lab-header-toggle"
            , Events.onClick (ToggledHeader lab.id)
            , Attr.attribute "aria-expanded"
                (if state.headerOpen then
                    "true"

                 else
                    "false"
                )
            ]
            [ Html.text
                (if state.headerOpen then
                    "Hide the module line and imports"

                 else
                    "Show the module line and imports"
                )
            ]
        , if state.headerOpen then
            Html.div [ Attr.class "lab-header" ] [ Code.block (String.trimRight lab.header) ]

          else
            Html.text ""
        , Code.editor
            { id = "editor-" ++ lab.id
            , value = state.body
            , onEdit = Edited lab.id
            , onRun = Requested lab.id
            , onLeave = LeftEditor lab.id
            }
        ]


actions : Lab.State -> Lab -> Html Msg
actions state lab =
    Html.div []
        [ if List.member PickTarget lab.extras then
            Html.div [ Attr.class "lab-targets" ]
                [ Html.span [ Attr.class "lab-targets-label" ] [ Html.text "Check it against:" ]
                , targets state lab
                ]

          else
            Html.text ""
        , buttons state lab
        ]


buttons : Lab.State -> Lab -> Html Msg
buttons state lab =
    Html.div [ Attr.class "lab-actions" ]
        ([ Html.button
            [ Attr.id ("run-" ++ lab.id), Attr.class "button button-primary", Events.onClick (Requested lab.id), Attr.disabled (state.outcome == Waiting) ]
            [ Html.text
                (if state.outcome == Waiting then
                    "Running"

                 else
                    "Run the prover"
                )
            ]
         , Html.span [ Attr.class "lab-shortcut" ] [ Html.text "or Cmd + Enter in the editor" ]
         ]
            -- Which buttons exist depends on the session alone, never on its
            -- state: a button that is used up is switched off and stays where
            -- it is, so nothing moves under the pointer.
            ++ [ Html.button [ Attr.class "button", Events.onClick (Reset lab.id), Attr.disabled (state.body == lab.body) ] [ Html.text "Reset" ] ]
            ++ (if List.isEmpty lab.hints then
                    []

                else
                    [ Html.button [ Attr.class "button", Events.onClick (Hinted lab.id), Attr.disabled (state.hints >= List.length lab.hints) ] [ Html.text "Hint" ] ]
               )
            ++ (if lab.pass == Explore then
                    []

                else
                    [ Html.button [ Attr.class "button", Events.onClick (Revealed lab.id), Attr.disabled state.solved ] [ Html.text "Show a solution" ] ]
               )
        )


targets : Lab.State -> Lab -> Html Msg
targets state lab =
    Html.div [ Attr.class "segmented", Attr.attribute "role" "group", Attr.attribute "aria-label" "Integer target" ]
        ([ ( Engine.Exact, "exact" ), ( Engine.JavaScript, "js" ), ( Engine.EcoNative, "eco-native" ) ]
            |> List.map
                (\( option, label ) ->
                    Html.button
                        [ Attr.classList [ ( "segment", True ), ( "segment-on", state.target == option ) ]
                        , Events.onClick (PickedTarget lab.id option)
                        ]
                        [ Html.text ("--target=" ++ label) ]
                )
        )


answer : Lab.State -> Lab -> Html Msg
answer state lab =
    Html.div [ Attr.class "lab-answer" ]
        (List.take state.hints lab.hints
            |> List.map (\hint -> Html.p [ Attr.class "lab-hint" ] (Html.strong [] [ Html.text "Hint. " ] :: Code.prose hint))
        )
        |> (\hintsBox -> Html.div [] [ hintsBox, outcome state lab ])


outcome : Lab.State -> Lab -> Html Msg
outcome state lab =
    case state.outcome of
        Idle ->
            Html.p [ Attr.class "lab-idle" ]
                [ Html.text
                    (if lab.auto then
                        "Starting the prover"

                     else
                        "Not run yet. Predict what the prover will say, then run it."
                    )
                ]

        Waiting ->
            Html.p [ Attr.class "lab-idle" ] [ Html.text "Running the real prover" ]

        Ran ranBody report ->
            Html.div [ Attr.classList [ ( "lab-report", True ), ( "lab-stale", ranBody /= state.body ) ] ]
                ([ if ranBody /= state.body then
                    Html.p [ Attr.class "lab-stale-note" ] [ Html.text "You edited the code after this run. Run again to refresh." ]

                   else
                    Html.text ""
                 ]
                    ++ List.map problem report.errors
                    ++ List.map (rowView state lab) report.rows
                    ++ unproven lab report
                    ++ [ verdict state lab ranBody report ]
                    ++ tamper state lab report
                )


problem : String -> Html Msg
problem message =
    Html.div [ Attr.class "row row-bad" ]
        [ Html.div [ Attr.class "row-head" ] [ Html.span [ Attr.class "row-mark" ] [ Html.text "✗" ], Html.span [ Attr.class "row-summary" ] [ Html.text "The prover could not read the file" ] ]
        , Code.output message
        ]


rowView : Lab.State -> Lab -> Engine.Row -> Html Msg
rowView state lab row =
    let
        ( good, summary ) =
            case row.verdict of
                Verified evidence ->
                    ( True
                    , if aboutCertificates lab then
                        "Verified, " ++ plural (List.length evidence.certificate.nodes) "certificate node"

                      else
                        "Verified"
                    )

                Unproved _ ->
                    ( False, "Not proved" )

                Registered ->
                    ( True, "Registered" )
    in
    Html.div [ Attr.classList [ ( "row", True ), ( "row-good", good ), ( "row-bad", not good ) ] ]
        ([ Html.div [ Attr.class "row-head" ]
            [ Html.span [ Attr.class "row-mark" ]
                [ Html.text
                    (if good then
                        "✓"

                     else
                        "✗"
                    )
                ]
            , Html.span [ Attr.class "row-name" ] [ Html.text row.name ]
            , kindBadge row.kind
            , Html.span [ Attr.class "row-summary" ] [ Html.text summary ]
            ]
         , if String.isEmpty row.goal then
            Html.text ""

           else
            Html.div [ Attr.class "row-goal" ] [ Html.span [ Attr.class "row-label" ] [ Html.text "goal" ], Code.output row.goal ]
         ]
            ++ (case row.verdict of
                    Unproved message ->
                        [ Html.div [ Attr.class "row-goal" ] [ Html.span [ Attr.class "row-label" ] [ Html.text "prover" ], Code.output message ] ]

                    Verified evidence ->
                        evidenceView state lab row evidence

                    Registered ->
                        []
               )
        )


{-| The size of a certificate means something only once certificates have
been taught. Everywhere else a proof is simply verified.
-}
aboutCertificates : Lab -> Bool
aboutCertificates lab =
    List.member ShowCertificate lab.extras || List.member Tamper lab.extras


kindBadge : Kind -> Html msg
kindBadge kind =
    case kind of
        Theorem ->
            Html.text ""

        Measure ->
            Html.span [ Attr.class "row-kind" ] [ Html.text "measure" ]

        Contract ->
            Html.span [ Attr.class "row-kind" ] [ Html.text "contract" ]


evidenceView : Lab.State -> Lab -> Engine.Row -> Engine.Evidence -> List (Html Msg)
evidenceView state lab row evidence =
    (if List.member ShowCertificate lab.extras then
        [ Html.div [ Attr.class "kernel" ]
            [ Html.p [ Attr.class "kernel-title" ] [ Html.text "Certificate" ]
            , Html.table [ Attr.class "kernel-table" ]
                [ Html.thead [] [ Html.tr [] (List.map heading [ "#", "node", "builds on", "what it says" ]) ]
                , Html.tbody []
                    (Engine.nodes evidence.certificate
                        |> List.indexedMap
                            (\index node ->
                                Html.tr []
                                    [ Html.td [ Attr.class "kernel-index", inColumn "#" ] [ Html.text (String.fromInt index) ]
                                    , Html.td [ Attr.class "kernel-rule" ] [ Html.text node.rule ]
                                    , Html.td [ Attr.class "kernel-uses", inColumn "builds on" ] [ Html.text (references node.uses) ]
                                    , Html.td [ Attr.class "kernel-fact", inColumn "what it says" ] [ Code.inline node.detail ]
                                    ]
                            )
                    )
                ]
            ]
        ]

     else
        []
    )
        ++ (if List.member ShowKernelSteps lab.extras then
                [ stepsView state lab row ]

            else
                []
           )


stepsView : Lab.State -> Lab -> Engine.Row -> Html Msg
stepsView state lab row =
    case state.steps of
        Just ( name, result ) ->
            if name /= row.name then
                stepsButton lab row

            else
                case result of
                    Err reason ->
                        Html.p [ Attr.class "lab-idle" ] [ Html.text reason ]

                    Ok steps ->
                        stepsTable state lab steps

        Nothing ->
            stepsButton lab row


{-| A long proof that carries assumptions is shown condensed at first: only
the steps that assume something, and the ones that close the proof.
-}
stepsTable : Lab.State -> Lab -> List Engine.Step -> Html Msg
stepsTable state lab steps =
    let
        total =
            List.length steps

        anyAssumed =
            List.any (.assumptions >> List.isEmpty >> not) steps

        condensable =
            anyAssumed && total > 16

        matters ( index, step ) =
            not (List.isEmpty step.assumptions) || index >= total - 2

        shown =
            steps
                |> List.indexedMap Tuple.pair
                |> (if condensable && not state.stepsFull then
                        List.filter matters

                    else
                        List.take 120
                   )
    in
    Html.div [ Attr.class "kernel" ]
        [ Html.p [ Attr.class "kernel-title" ]
            ([ Html.text ("The kernel's own steps: " ++ plural total "rule") ]
                ++ (if condensable then
                        [ Html.button [ Attr.class "button button-small", Events.onClick (ToggledSteps lab.id) ]
                            [ Html.text
                                (if state.stepsFull then
                                    "Show only the steps that assume something"

                                 else
                                    "Show all " ++ String.fromInt total
                                )
                            ]
                        ]

                    else
                        []
                   )
                ++ [ Html.button [ Attr.class "button button-small", Events.onClick (HidSteps lab.id) ] [ Html.text "Hide" ] ]
            )
        , Html.table [ Attr.class "kernel-table" ]
            [ Html.thead []
                [ Html.tr []
                    (List.map heading
                        ([ "#", "rule", "from" ]
                            ++ (if anyAssumed then
                                    [ "assuming" ]

                                else
                                    []
                               )
                            ++ [ "fact now held" ]
                        )
                    )
                ]
            , Html.tbody []
                (shown
                    |> List.map
                        (\( index, step ) ->
                            Html.tr [ Attr.classList [ ( "kernel-assumes", not (List.isEmpty step.assumptions) ) ] ]
                                ([ Html.td [ Attr.class "kernel-index", inColumn "#" ] [ Html.text (String.fromInt index) ]
                                 , Html.td [ Attr.class "kernel-rule" ] [ Html.text step.rule ]
                                 , Html.td [ Attr.class "kernel-uses", inColumn "from" ] [ Html.text (references step.premises) ]
                                 ]
                                    ++ (if anyAssumed then
                                            [ Html.td [ Attr.class "kernel-fact", inColumn "assuming" ] (List.map Code.inline step.assumptions) ]

                                        else
                                            []
                                       )
                                    ++ [ Html.td [ Attr.class "kernel-fact", inColumn "fact now held" ] [ Code.inline step.conclusion ] ]
                                )
                        )
                )
            ]
        , if condensable && not state.stepsFull then
            Html.p [ Attr.class "lab-idle" ]
                [ Html.text (String.fromInt (total - List.length shown) ++ " steps that assume nothing are folded away.") ]

          else if total > 120 then
            Html.p [ Attr.class "lab-idle" ] [ Html.text ("Showing the first 120 of " ++ String.fromInt total ++ ".") ]

          else
            Html.text ""
        ]


stepsButton : Lab -> Engine.Row -> Html Msg
stepsButton lab row =
    Html.button [ Attr.class "button", Events.onClick (AskedSteps lab.id row.name) ]
        [ Html.text "Show the kernel's own steps" ]


heading : String -> Html msg
heading title =
    Html.th [] [ Html.text title ]


{-| On a phone the table has no room for columns: every row is stacked, and
each cell says which column it came from.
-}
inColumn : String -> Html.Attribute msg
inColumn name =
    Attr.attribute "data-label" name


references : List Int -> String
references indices =
    indices
        |> List.map String.fromInt
        |> String.join ", "


unproven : Lab -> Engine.Report -> List (Html Msg)
unproven lab report =
    if List.member ShowUnproven lab.extras && not (List.isEmpty report.unproven) then
        [ Html.p [ Attr.class "lab-note" ]
            (Html.text "Not shown to terminate: "
                :: (report.unproven |> List.map Code.inline |> List.intersperse (Html.text ", "))
            )
        ]

    else
        []


verdict : Lab.State -> Lab -> String -> Engine.Report -> Html Msg
verdict state lab ranBody report =
    case state.reference |> Maybe.andThen (\expected -> Lab.judge lab expected ranBody report) of
        Just Lab.Passed ->
            Html.p [ Attr.class "lab-verdict lab-passed" ] (Code.prose (passedText lab report))

        Just (Lab.NotYet reason) ->
            Html.p [ Attr.class "lab-verdict lab-open" ] (Html.strong [] [ Html.text "Not yet. " ] :: Code.prose reason)

        Nothing ->
            Html.text ""


{-| A task that only asks for a statement passes while the prover still says
"Not proved". Say so, or the green and the red next to each other read as a
contradiction.
-}
passedText : Lab -> Engine.Report -> String
passedText lab report =
    case lab.pass of
        StateGoal _ ->
            if List.all (.verdict >> isVerified) report.rows then
                "✓ That is it."

            else
                "✓ That is it: the goal matches. It still says Not proved because `todo` is not a reason, and stating the claim was the whole task."

        _ ->
            "✓ That is it."


tamper : Lab.State -> Lab -> Engine.Report -> List (Html Msg)
tamper state lab report =
    if List.member Tamper lab.extras && List.any (.verdict >> isVerified) report.rows then
        [ Html.div [ Attr.class "tamper" ]
            [ Html.p [ Attr.class "kernel-title" ] [ Html.text "Each button hands the four checks a doctored certificate." ]
            , Html.div [ Attr.class "tamper-buttons" ]
                -- In the order of the checks that catch them.
                ([ ( Honest, "Honest certificate" )
                 , ( SwapGoal, "Swap in an easier goal" )
                 , ( StarveFuel, "Claim one step less fuel" )
                 , ( MisuseRule, "Chain two facts that do not meet" )
                 , ( DropLastNode, "Drop the last node" )
                 , ( AssumeTheGoal, "Just assume the goal" )
                 ]
                    |> List.map
                        (\( attack, label ) ->
                            Html.button
                                [ Attr.classList [ ( "button", True ), ( "button-on", Maybe.map Tuple.first state.attack == Just attack ) ]
                                , Events.onClick (Attacked lab.id attack)
                                ]
                                [ Html.text label ]
                        )
                )
            , case state.attack of
                Just ( _, Ok audit ) ->
                    auditView audit

                Just ( _, Err reason ) ->
                    Html.p [ Attr.class "lab-idle" ] [ Html.text reason ]

                Nothing ->
                    Html.text ""
            ]
        ]

    else
        []


auditView : Audit -> Html msg
auditView audit =
    case audit of
        Accepted ->
            Html.p [ Attr.class "lab-verdict lab-passed" ] [ Html.text "✓ Accepted. All four checks pass." ]

        GoalMismatch ->
            Html.p [ Attr.class "lab-verdict lab-rejected" ] [ Html.text "✗ Rejected at check 1: the goal inside the certificate is not the goal read from your source." ]

        DoesNotExpand ->
            Html.p [ Attr.class "lab-verdict lab-rejected" ] [ Html.text "✗ Rejected at check 2: a node does not expand into kernel rules (it points at a fact that is not there, or its fuel does not reach the value it promised)." ]

        StepRefused index rule ->
            Html.p [ Attr.class "lab-verdict lab-rejected" ] [ Html.text ("✗ Rejected at check 3: the kernel refused rule " ++ rule ++ " at step " ++ String.fromInt index ++ ". The facts it was handed do not fit the rule.") ]

        NotClosed assumptions ->
            Html.p [ Attr.class "lab-verdict lab-rejected" ]
                (Html.text "✗ Rejected at check 4: the last theorem is not the goal with nothing assumed."
                    :: (if List.isEmpty assumptions then
                            []

                        else
                            Html.text " It still assumes " :: (assumptions |> List.map Code.inline |> List.intersperse (Html.text ", "))
                       )
                )


isVerified : Engine.Verdict -> Bool
isVerified result =
    case result of
        Verified _ ->
            True

        Unproved _ ->
            False

        Registered ->
            False


plural : Int -> String -> String
plural count noun =
    String.fromInt count
        ++ " "
        ++ noun
        ++ (if count == 1 then
                ""

            else
                "s"
           )
