module ElmTests exposing (Report, build, execute, passed, suite)

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E


type alias Case =
    { label : String, passed : Bool, failure : String }


type alias Report =
    { ok : Bool, error : String, results : List Case }


report : D.Decoder Report
report =
    D.map3 Report
        (D.field "ok" D.bool)
        (D.field "error" D.string)
        (D.field "results"
            (D.list
                (D.map3 Case
                    (D.field "label" D.string)
                    (D.field "passed" D.bool)
                    (D.field "failure" D.string)
                )
            )
        )


passed : Report -> Bool
passed result =
    result.ok && result.error == "" && not (List.isEmpty result.results) && List.all .passed result.results


build : String -> String -> Task ()
build cwd target =
    IO.all
        [ IO.remove target
        , IO.success (IO.process cwd "elm" [ "make", "TestMain.elm", "--output=" ++ target ])
        ]


execute : Context -> String -> Int -> Task Report
execute ctx path seed =
    IO.probe ctx path "TestMain" (E.int seed)
        |> IO.run 0
        |> andThen (.stdout >> IO.json report)


suite : Context -> Task ()
suite ctx =
    let
        output =
            ctx.work ++ "/suite.js"

        row item =
            if item.passed then
                "  [OK]   " ++ item.label

            else
                "  [FAIL] " ++ item.label ++ "\n          " ++ item.failure

        finish result =
            let
                count xs =
                    String.fromInt (List.length xs)

                headline =
                    "Elm tests: "
                        ++ (if passed result then
                                "PASS"

                            else
                                "FAIL"
                           )
                        ++ " ("
                        ++ count (List.filter .passed result.results)
                        ++ "/"
                        ++ count result.results
                        ++ " passed, 100 fuzz runs/property)"
            in
            IO.all
                [ IO.log (String.join "\n" (headline :: List.map row result.results))
                , IO.check
                    (if result.error == "" then
                        "Elm test failures or empty suite"

                     else
                        result.error
                    )
                    (passed result)
                ]
    in
    build ctx.tests output |> andThen (\_ -> execute ctx output 20261227) |> andThen finish
