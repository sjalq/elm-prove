module IO exposing
    ( Command
    , Context
    , Outcome
    , Task(..)
    , all
    , andThen
    , append
    , check
    , chmod
    , collect
    , compile
    , copy
    , decode
    , each
    , exec
    , execPair
    , fromResult
    , json
    , label
    , link
    , list
    , log
    , map
    , mkdir
    , probe
    , process
    , read
    , real
    , remove
    , run
    , stat
    , stderr
    , stdout
    , success
    , symlink
    , temporary
    , umask
    , worker
    , write
    )

{-| One outstanding port operation. A failed expectation has no continuation.
A child can only report success after every preceding operation completed.
-}

import Json.Decode as D exposing (Decoder)
import Json.Encode as E


type alias Context =
    { root : String
    , tests : String
    , work : String
    , scratch : String
    , node : String
    , bin : String
    , driver : String
    , args : List String
    , child : Bool
    }


type Task a
    = Done a
    | Failed String
    | Perform E.Value (E.Value -> Task a)


andThen : (a -> Task b) -> Task a -> Task b
andThen next task =
    case task of
        Done value ->
            next value

        Failed reason ->
            Failed reason

        Perform message resume ->
            Perform message (resume >> andThen next)


map : (a -> b) -> Task a -> Task b
map fn =
    andThen (fn >> Done)


label : String -> Task a -> Task a
label description task =
    case task of
        Failed reason ->
            Failed (description ++ "\n" ++ reason)

        Perform message resume ->
            Perform message (resume >> label description)

        Done _ ->
            task


check : String -> Bool -> Task ()
check description ok =
    if ok then
        Done ()

    else
        Failed description


each : (a -> Task ()) -> List a -> Task ()
each apply items =
    case items of
        [] ->
            Done ()

        item :: rest ->
            apply item |> andThen (\_ -> each apply rest)


all : List (Task ()) -> Task ()
all =
    each identity


collect : (a -> Task b) -> List a -> Task (List b)
collect apply items =
    let
        loop rev pending =
            case pending of
                [] ->
                    Done (List.reverse rev)

                item :: rest ->
                    apply item |> andThen (\value -> loop (value :: rev) rest)
    in
    loop [] items


fromResult : Result String a -> Task a
fromResult result =
    case result of
        Ok value ->
            Done value

        Err reason ->
            Failed reason


decode : Decoder a -> E.Value -> Task a
decode decoder value =
    D.decodeValue decoder value |> Result.mapError D.errorToString |> fromResult


json : Decoder a -> String -> Task a
json decoder text =
    D.decodeString decoder text |> Result.mapError D.errorToString |> fromResult


request : String -> List ( String, E.Value ) -> Decoder a -> Task a
request op fields decoder =
    let
        resume reply =
            case D.decodeValue (D.field "error" D.string) reply of
                Ok reason ->
                    Failed (op ++ " failed. " ++ reason)

                Err _ ->
                    decode (D.field "value" decoder) reply
    in
    Perform (E.object (string "op" op :: fields)) resume


string : String -> String -> ( String, E.Value )
string key value =
    ( key, E.string value )


action : String -> List ( String, E.Value ) -> Task ()
action op fields =
    request op fields (D.succeed ())


stderr : String -> Task ()
stderr text =
    action "stderr" [ string "text" text ]


stdout : String -> Task ()
stdout text =
    action "stdout" [ string "text" text ]


log : String -> Task ()
log text =
    stdout (text ++ "\n")


file : String -> ( String, E.Value )
file =
    string "path"


read : String -> Task String
read path =
    request "read" [ file path ] D.string


write : String -> String -> Task ()
write path text =
    action "write" [ file path, string "text" text ]


append : String -> List Int -> Task ()
append path bytes =
    action "append" [ file path, ( "bytes", E.list E.int bytes ) ]


real : String -> Task String
real path =
    request "real" [ file path ] D.string


temporary : String -> (String -> Task a) -> Task a
temporary prefix use =
    request "temp" [ file prefix ] D.string |> andThen real |> andThen use


list : String -> Task (List String)
list path =
    request "list" [ file path ] (D.list D.string) |> map List.sort


mkdir : String -> Task ()
mkdir path =
    action "mkdir" [ file path ]


copy : String -> String -> Task ()
copy path destination =
    action "copy" [ file path, string "to" destination ]


link : String -> String -> Task ()
link path destination =
    action "link" [ file path, string "to" destination ]


symlink : String -> String -> String -> Task ()
symlink kind path destination =
    action "symlink" [ file path, string "to" destination, string "type" kind ]


remove : String -> Task ()
remove path =
    action "unlink" [ file path ]


stat : String -> Task { mode : Int, link : Bool, file : Bool, directory : Bool }
stat path =
    request "stat"
        [ file path ]
        (D.map4 (\mode linked regular dir -> { mode = mode, link = linked, file = regular, directory = dir })
            (D.field "mode" D.int)
            (D.field "link" D.bool)
            (D.field "file" D.bool)
            (D.field "directory" D.bool)
        )


chmod : String -> Int -> Task ()
chmod path mode =
    action "chmod" [ file path, ( "mode", E.int mode ) ]


umask : Int -> Task Int
umask mode =
    request "umask" [ ( "mode", E.int mode ) ] D.int


type alias Command =
    { cwd : String
    , command : String
    , args : List String
    , timeout : Int
    , input : String
    , inherit : Bool
    , supervise : Bool
    , env : List ( String, String )
    }


type alias Outcome =
    { status : Maybe Int, signal : Maybe String, error : Maybe String, stdout : String, stderr : String }


process : String -> String -> List String -> Command
process cwd command args =
    Command cwd command args 60000 "" True False []


encodeCommand : Command -> E.Value
encodeCommand cmd =
    E.object
        [ string "cwd" cmd.cwd
        , string "command" cmd.command
        , ( "args", E.list E.string cmd.args )
        , ( "timeout", E.int cmd.timeout )
        , ( "maxBuffer", E.int (32 * 1024 * 1024) )
        , string "input" cmd.input
        , ( "inherit", E.bool cmd.inherit )
        , ( "supervise", E.bool cmd.supervise )
        , ( "env", E.object (List.map (Tuple.mapSecond E.string) cmd.env) )
        ]


outcome : Int -> Decoder Outcome
outcome i =
    D.index i
        (D.map5 Outcome
            (D.field "status" (D.nullable D.int))
            (D.field "signal" (D.nullable D.string))
            (D.field "error" (D.nullable D.string))
            (D.field "stdout" D.string)
            (D.field "stderr" D.string)
        )


exec : Command -> Task Outcome
exec cmd =
    request "exec" [ ( "commands", E.list encodeCommand [ cmd ] ) ] (outcome 0)


execPair : Command -> Command -> Task ( Outcome, Outcome )
execPair a b =
    request "exec"
        [ ( "commands", E.list encodeCommand [ a, b ] ) ]
        (D.map2 Tuple.pair (outcome 0) (outcome 1))


run : Int -> Command -> Task Outcome
run status cmd =
    let
        verdict result =
            if result.error == Nothing && result.signal == Nothing && result.status == Just status then
                Done result

            else
                Failed
                    (String.join " " (cmd.command :: cmd.args)
                        ++ " expected exit "
                        ++ String.fromInt status
                        ++ ", got "
                        ++ (Maybe.map String.fromInt result.status |> Maybe.withDefault "no exit")
                        ++ " "
                        ++ String.join " " (List.filterMap identity [ result.error, result.signal ])
                        ++ "\n"
                        ++ String.left 2000 result.stderr
                        ++ String.left 1200 result.stdout
                    )
    in
    exec cmd |> andThen verdict


success : Command -> Task ()
success command =
    run 0 command |> map (always ())


compile : String -> String -> String -> Task ()
compile dir main destination =
    success (process dir "elm" [ "make", main, "--optimize", "--output=" ++ destination ])


probe : Context -> String -> String -> E.Value -> Command
probe ctx path name flags =
    let
        cmd =
            process ctx.root ctx.node [ "--stack-size=984", ctx.tests ++ "/worker.js" ]
    in
    { cmd | timeout = 15000, input = E.encode 0 (E.object [ string "file" path, string "name" name, ( "flags", flags ), string "ready" "ready\n" ]) }


worker : Context -> E.Value -> Decoder a -> Task a
worker ctx payload =
    request "worker"
        [ file (ctx.root ++ "/dist/elm-prove.js")
        , ( "request", payload )
        , ( "timeout", E.int 30000 )
        ]
