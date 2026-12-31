port module Verify exposing (main)

{-| Run by node while building: hands the audit's findings and every code
snippet in the course back to the build script.
-}

import Course.Audit as Audit exposing (Shape(..))
import Course.Content as Content
import Course.Engine as Engine
import Course.Skill as Skill
import Course.Tree as Tree
import Json.Decode as Decode
import Json.Encode as Encode


port report : Encode.Value -> Cmd msg


main : Program Decode.Value () ()
main =
    Platform.worker
        { init = \flags -> ( (), report (answer flags) )
        , update = \_ model -> ( model, Cmd.none )
        , subscriptions = \_ -> Sub.none
        }


answer : Decode.Value -> Encode.Value
answer flags =
    case Decode.decodeValue (Decode.field "repo" (Decode.list file)) flags of
        Err problem ->
            Encode.object
                [ ( "findings"
                  , Encode.list identity
                        [ Encode.object
                            [ ( "place", Encode.string "build" )
                            , ( "problem", Encode.string (Decode.errorToString problem) )
                            ]
                        ]
                  )
                , ( "snippets", Encode.list identity [] )
                , ( "transcripts", Encode.list identity [] )
                ]

        Ok repo ->
            Encode.object
                [ ( "findings"
                  , Audit.findings repo
                        |> Encode.list
                            (\finding ->
                                Encode.object
                                    [ ( "place", Encode.string finding.place )
                                    , ( "problem", Encode.string finding.problem )
                                    ]
                            )
                  )
                , ( "snippets"
                  , Audit.snippets
                        |> Encode.list
                            (\snippet ->
                                Encode.object
                                    [ ( "place", Encode.string snippet.place )
                                    , ( "shape"
                                      , Encode.string
                                            (case snippet.shape of
                                                Module ->
                                                    "module"

                                                Declarations ->
                                                    "declarations"

                                                Expression ->
                                                    "expression"
                                            )
                                      )
                                    , ( "code", Encode.string snippet.code )
                                    ]
                            )
                  )
                , ( "checks", Encode.list check Tree.all )
                , ( "budget", Encode.int Audit.budget )
                , ( "transcripts"
                  , Audit.transcripts
                        |> Encode.list
                            (\transcript ->
                                Encode.object
                                    [ ( "place", Encode.string transcript.place )
                                    , ( "command", Encode.string transcript.command )
                                    , ( "printed", Encode.string transcript.printed )
                                    ]
                            )
                  )
                ]


file : Decode.Decoder Engine.File
file =
    Decode.map2 Engine.File
        (Decode.field "path" Decode.string)
        (Decode.field "content" Decode.string)


{-| How each skill is mastered, for the browser test: the solution to type,
or the options to pick.
-}
check : Skill.SkillId -> Encode.Value
check id =
    let
        meta =
            Tree.meta id
    in
    Encode.object
        ([ ( "slug", Encode.string (Tree.slug id) )
         , ( "title", Encode.string meta.title )
         , ( "row", Encode.int (Tuple.second meta.at) )
         , ( "needs", Encode.list (Tree.slug >> Encode.string) meta.needs )
         , ( "words", Encode.int (Audit.wordsUsed (Content.lesson id)) )
         , ( "figures"
           , Content.figures id
                |> Encode.list
                    (\figure ->
                        Encode.object
                            [ ( "id", Encode.string figure.id )
                            , ( "frames", Encode.int (List.length figure.frames) )
                            ]
                    )
           )
         , ( "labs"
           , Content.labs id
                |> Encode.list
                    (\lab ->
                        Encode.object
                            [ ( "id", Encode.string lab.id )
                            , ( "auto", Encode.bool lab.auto )
                            ]
                    )
           )
         ]
            ++ (case Skill.labOf (Content.lesson id).check of
                    Just lab ->
                        [ ( "lab", Encode.string lab.id )
                        , ( "solution", Encode.string lab.solution )
                        ]

                    Nothing ->
                        []
               )
            ++ (case Skill.questionsOf (Content.lesson id).check of
                    [] ->
                        []

                    questions ->
                        [ ( "answers"
                          , questions
                                |> Encode.list
                                    (\question ->
                                        question.options
                                            |> List.indexedMap Tuple.pair
                                            |> List.filter (Tuple.second >> .correct)
                                            |> Encode.list (Tuple.first >> Encode.int)
                                    )
                          )
                        ]
               )
        )
