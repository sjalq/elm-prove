module Projects exposing (Diagnostic, compileError, manifest, sources)

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit exposing (Key(..), replace)
import Scenario exposing (Source)


type alias Diagnostic =
    { moduleName : String, path : String, problems : List Problem }


type alias Problem =
    { title : String, message : String }


compileError : String -> String -> Task (List Diagnostic)
compileError dir path =
    let
        problem =
            D.map2 Problem (D.field "title" D.string) (D.field "message" (D.map (E.encode 0) D.value))

        diagnostic =
            D.map3 Diagnostic (D.field "name" D.string) (D.field "path" D.string) (D.field "problems" (D.list problem))

        inspect ( kind, errors ) =
            if kind == "compile-errors" && not (List.isEmpty errors) then
                Done errors

            else
                Failed ("Not an Elm source diagnostic for " ++ path)
    in
    IO.run 1 (IO.process dir "elm" [ "make", path, "--report=json", "--output=/dev/null" ])
        |> andThen (.stderr >> IO.json (D.map2 Tuple.pair (D.field "type" D.string) (D.field "errors" (D.list diagnostic))))
        |> andThen inspect


manifest : String -> String -> Task ()
manifest base dir =
    IO.read (base ++ "/elm.json")
        |> andThen (IO.json D.value)
        |> andThen (replace [ Field "source-directories" ] (E.list E.string [ "." ]))
        |> andThen (E.encode 0 >> IO.write (dir ++ "/elm.json"))


sources : Context -> List String -> Task (List Source)
sources ctx paths =
    IO.collect (\path -> IO.read (ctx.root ++ "/" ++ path) |> IO.map (Source path)) paths
