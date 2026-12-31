module Course.Icon exposing (back, branch, logo, moon, play, skill, sun)

{-| The small drawings: one for every skill, shown on its card in the tree and
at the head of its lesson, and a few for the page itself.

Each is drawn on a 24 by 24 grid with a round pen two units wide. A `d` that
starts with `!` is filled in instead of outlined.

-}

import Course.Skill exposing (Branch(..), SkillId(..))
import Svg exposing (Svg)
import Svg.Attributes as SvgAttr


{-| The pictogram of a skill.
-}
skill : SkillId -> Svg msg
skill id =
    draw (strokes id)


branch : Branch -> Svg msg
branch which =
    draw
        (case which of
            Stating ->
                strokes Claim

            Proving ->
                strokes ProveIt

            Bounding ->
                strokes FinePrint

            Trusting ->
                strokes TrustedBase

            Summit ->
                strokes Understand
        )


draw : List String -> Svg msg
draw paths =
    Svg.svg [ SvgAttr.viewBox "0 0 24 24", SvgAttr.class "icon", SvgAttr.width "24", SvgAttr.height "24" ]
        (List.map
            (\d ->
                if String.startsWith "!" d then
                    Svg.path [ SvgAttr.d (String.dropLeft 1 d), SvgAttr.class "icon-fill" ] []

                else
                    Svg.path [ SvgAttr.d d, SvgAttr.class "icon-stroke" ] []
            )
            paths
        )


strokes : SkillId -> List String
strokes id =
    case id of
        -- three samples, and a line that covers everything
        TestVsProof ->
            [ "!M5 6.2a1.8 1.8 0 100 3.6 1.8 1.8 0 000-3.6zM12 6.2a1.8 1.8 0 100 3.6 1.8 1.8 0 000-3.6zM19 6.2a1.8 1.8 0 100 3.6 1.8 1.8 0 000-3.6z", "M3.5 16.5h17" ]

        -- something said out loud
        Claim ->
            [ "M4 5h16v10.5h-8.5L7 19.5v-4H4z", "M8.5 9h7M8.5 12h4.5" ]

        -- the sign for every
        ForEvery ->
            [ "M5 5l7 15 7-15", "M7.6 10.5h8.8" ]

        -- a funnel
        Condition ->
            [ "M4 5h16l-6 7.5V19l-4-2v-4.5z" ]

        -- two statements joined
        Connectives ->
            [ "M9 6.5a5.5 5.5 0 100 11 5.5 5.5 0 000-11z", "M15 6.5a5.5 5.5 0 100 11 5.5 5.5 0 000-11z" ]

        -- a pencil
        SayIt ->
            [ "M4 20l1.2-4.8L16 4.4l3.6 3.6L8.8 18.8z", "M13.6 6.8l3.6 3.6" ]

        -- a value getting shorter line by line
        Evaluation ->
            [ "M4 6h16M4 12h11M4 18h6", "M17.5 14.5v5m0 0l-2.4-2.4m2.4 2.4l2.4-2.4" ]

        -- both sides the same
        Refl ->
            [ "M5 9h14M5 15h14" ]

        -- a box nobody has opened
        Unknowns ->
            [ "M4.5 4.5h15v15h-15z", "M9.6 9.6a2.5 2.5 0 114 2c-.9.6-1.6 1.1-1.6 2.3", "!M12 16.2a1 1 0 100 2 1 1 0 000-2z" ]

        -- a wall
        Stuck ->
            [ "M3.5 6h17v12h-17zM3.5 12h17M9.5 6v6M14.5 12v6" ]

        -- a fork
        Cases ->
            [ "M12 20v-7M12 13L6 5.5M12 13l6-7.5" ]

        -- one thing put in place of another
        Rewrite ->
            [ "M4.5 9h13.5l-3.2-3.2M19.5 15H6l3.2 3.2" ]

        -- a ladder
        Induction ->
            [ "M8 3v18M16 3v18M8 7.5h8M8 12h8M8 16.5h8" ]

        -- sums
        Arithmetic ->
            [ "M4.5 8h6M7.5 5v6M13.5 16.5h6", "M14 5.5l5 5M19 5.5l-5 5", "M4.5 15h6M4.5 18h6" ]

        -- not the same thing as
        NotFalse ->
            [ "M5 9h14M5 15h14M16 4.5l-8 15" ]

        -- a key
        Hypotheses ->
            [ "M7.5 8.5a3.5 3.5 0 100 7 3.5 3.5 0 000-7z", "M11 12h9.5M17.5 12v3M20.5 12v2.5" ]

        -- no way through
        Impossible ->
            [ "M12 4a8 8 0 100 16 8 8 0 000-16z", "M6.4 6.4l11.2 11.2" ]

        -- one half done, one to do
        BothHalves ->
            [ "!M12 4a8 8 0 000 16z", "M12 4a8 8 0 010 16M12 4v16" ]

        -- a spark
        Auto ->
            [ "M11 3.5l1.9 5.6 5.6 1.9-5.6 1.9L11 18.5l-1.9-5.6L3.5 11l5.6-1.9z", "M18.5 15.5v5M16 18h5" ]

        -- the box that ends a proof, ticked
        ProveIt ->
            [ "M4.5 4.5h15v15h-15z", "M8 12.4l2.8 2.8L16.2 9" ]

        -- a prompt
        CommandLine ->
            [ "M4.5 6.5L10 12l-5.5 5.5M12.5 18h7" ]

        -- round and round
        Termination ->
            [ "M12 12c-1.6-3.2-3.2-4.5-5-4.5a4.5 4.5 0 100 9c1.8 0 3.4-1.3 5-4.5zm0 0c1.6 3.2 3.2 4.5 5 4.5a4.5 4.5 0 100-9c-1.8 0-3.4 1.3-5 4.5z" ]

        -- smaller inside smaller
        Structural ->
            [ "M3.5 3.5h17v17h-17z", "M8 8h8v8H8z", "!M12 10.8a1.2 1.2 0 100 2.4 1.2 1.2 0 000-2.4z" ]

        -- bars that keep getting shorter
        Measure ->
            [ "M5 19.5V4.5M10 19.5V9M15 19.5v-6.5M20 19.5v-2.5" ]

        -- a signed sheet
        Contracts ->
            [ "M6 3.5h8.5L18.5 7.5v13H6z", "M9 10h6.5M9 13.5h6.5M9 17h3.5" ]

        -- a number line
        Targets ->
            [ "M2.5 12h19M6 9v6M12 8v8M18 9v6" ]

        -- a shield, half of it filled
        FinePrint ->
            [ "M12 3.5l7 2.8v5.2c0 4.4-2.8 7.4-7 9-4.2-1.6-7-4.6-7-9V6.3z", "!M12 3.5v17c-4.2-1.6-7-4.6-7-9V6.3z" ]

        -- looking, and a tick
        FindVsCheck ->
            [ "M10 4a6 6 0 100 12 6 6 0 000-12z", "M14.4 14.4L20 20", "M7.4 10.2l1.9 1.9 3.3-3.6" ]

        -- what you have, a bar, what you may conclude
        Rules ->
            [ "M4.5 7.5h5.5M14 7.5h5.5M3.5 12h17M8 16.5h8" ]

        -- a padlock
        TheoremType ->
            [ "M6 11h12v9.5H6z", "M8.5 11V8a3.5 3.5 0 017 0v3", "!M12 14.4a1.3 1.3 0 100 2.6 1.3 1.3 0 000-2.6z" ]

        -- the sign for from this, that
        Assumptions ->
            [ "M7 5v14M7 12h11.5" ]

        -- a rosette
        Certificate ->
            [ "M12 3.5a5.5 5.5 0 100 11 5.5 5.5 0 000-11z", "M8.8 13.5L7.5 21l4.5-2.6 4.5 2.6-1.3-7.5" ]

        -- once more from the start
        Replay ->
            [ "M19 12a7 7 0 11-2.1-5", "M19.5 3.5v4.5H15" ]

        -- one stage after another
        Pipeline ->
            [ "M2.5 9h5v6h-5zM9.5 9h5v6h-5zM16.5 9h5v6h-5z", "M7.5 12h2M14.5 12h2" ]

        -- a check that comes back round to itself
        SelfCheck ->
            [ "M19.5 12a7.5 7.5 0 11-2.6-5.7", "M20 4v4.5h-4.5", "M8.4 12.3l2.5 2.5 4.6-5" ]

        -- what everything else rests on
        TrustedBase ->
            [ "M3.5 20h17M5.5 20v-9M10 20v-9M14 20v-9M18.5 20v-9M3 11h18L12 4z" ]

        -- a flag on the top
        Understand ->
            [ "M3 20.5l6.5-11 4 6 2.2-3 5.3 8z", "M9.5 9.5V3l5 2-5 2" ]



-- THE PAGE'S OWN


{-| Three blocks standing on each other.
-}
logo : Svg msg
logo =
    Svg.svg [ SvgAttr.viewBox "0 0 24 24", SvgAttr.class "logo", SvgAttr.width "24", SvgAttr.height "24" ]
        [ Svg.rect [ SvgAttr.class "logo-a", SvgAttr.x "2", SvgAttr.y "15.5", SvgAttr.width "20", SvgAttr.height "6.5", SvgAttr.rx "2" ] []
        , Svg.rect [ SvgAttr.class "logo-b", SvgAttr.x "5", SvgAttr.y "8.5", SvgAttr.width "14", SvgAttr.height "6.5", SvgAttr.rx "2" ] []
        , Svg.rect [ SvgAttr.class "logo-c", SvgAttr.x "8.5", SvgAttr.y "1.5", SvgAttr.width "7", SvgAttr.height "6.5", SvgAttr.rx "2" ] []
        ]


back : Svg msg
back =
    draw [ "M14.5 5.5L8 12l6.5 6.5" ]


play : Svg msg
play =
    draw [ "!M8 5.2v13.6a.8.8 0 001.2.7l11-6.8a.8.8 0 000-1.4l-11-6.8a.8.8 0 00-1.2.7z" ]


sun : Svg msg
sun =
    draw [ "M12 7.5a4.5 4.5 0 100 9 4.5 4.5 0 000-9z", "M12 2.5v2M12 19.5v2M2.5 12h2M19.5 12h2M5.3 5.3l1.4 1.4M17.3 17.3l1.4 1.4M5.3 18.7l1.4-1.4M17.3 6.7l1.4-1.4" ]


moon : Svg msg
moon =
    draw [ "M19.5 14.2A8 8 0 019.8 4.5a8 8 0 109.7 9.7z" ]
