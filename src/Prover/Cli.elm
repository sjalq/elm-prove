port module Prover.Cli exposing (main)

{-| Command-line policy and reporting over a single file port. Each read or
write can only resume the continuation that requested it.
-}

import Bitwise
import Json.Decode as D exposing (Decoder)
import Json.Encode as E
import Prover.Input as Input
import Prover.Lower exposing (SourceFile)
import Prover.Main as Main exposing (Command(..), Report, Row)
import Prover.Numeric as Num
import Prover.Targets as Targets exposing (Targets)
import Prover.Verification exposing (Status(..))
import Set exposing (Set)


port output : E.Value -> Cmd msg


port input : (E.Value -> msg) -> Sub msg


type alias Flags =
    { args : List String, root : String }


type alias Failure =
    { code : String, message : String }


type Step
    = Exit Bool String
    | Error String
    | Request String String E.Value (Result Failure E.Value -> Step)


type alias Model =
    { json : Bool, resume : Result Failure E.Value -> Step }


main : Program Flags Model E.Value
main =
    Platform.worker
        { init = \flags -> advance (List.member "--json" flags.args) (start flags)
        , update = \raw model -> advance model.json (model.resume (decodeReply raw))
        , subscriptions = \_ -> input identity
        }


decodeReply : E.Value -> Result Failure E.Value
decodeReply raw =
    let
        error =
            D.map2 Failure (D.field "code" D.string) (D.field "message" D.string)
    in
    case D.decodeValue (D.oneOf [ D.map Err (D.field "error" error), D.map Ok (D.field "value" D.value) ]) raw of
        Ok result ->
            result

        Err problem ->
            Err (Failure "IO" (D.errorToString problem))


advance : Bool -> Step -> ( Model, Cmd E.Value )
advance json step =
    case step of
        Request op path payload next ->
            ( Model json next
            , output (E.object [ ( "op", E.string op ), ( "path", E.string path ), ( "payload", payload ) ])
            )

        Error reason ->
            let
                message =
                    if json then
                        E.encode 2 (E.object [ ( "ok", E.bool False ), ( "results", E.list identity [] ), ( "errors", E.list E.string [ reason ] ) ])

                    else
                        "elm-prove: FAIL (0/0 verified)\n  [ERROR] " ++ Input.printable reason
            in
            advance json (Exit False message)

        Exit ok text ->
            ( Model json (\_ -> Error "Unexpected file response")
            , output
                (E.object
                    [ ( "op", E.string "exit" )
                    , ( "text", E.string (text ++ "\n") )
                    , ( "status"
                      , E.int
                            (if ok then
                                0

                             else
                                1
                            )
                      )
                    ]
                )
            )


decode : Decoder a -> (a -> Step) -> Result Failure E.Value -> Step
decode decoder next reply =
    case reply of
        Err cause ->
            Error cause.message

        Ok value ->
            case D.decodeValue decoder value of
                Ok data ->
                    next data

                Err problem ->
                    Error (D.errorToString problem)


read : String -> (String -> Step) -> Step
read path next =
    Request "read" path E.null (decode D.string (\bytes -> continue next (Input.utf8 bytes)))


continue : (a -> Step) -> Result String a -> Step
continue next result =
    case result of
        Ok value ->
            next value

        Err reason ->
            Error reason


usage : String
usage =
    """elm-prove, Zero-syntax theorem prover for Elm

Usage:
  elm-prove check [dir-or-file ...] [--target=TARGET] [--spec] [--certificate=<out.json>] [--json]
  elm-prove self-check [--certificate=<out.json>] [--json]
  elm-prove replay <bundle.json> [--target=TARGET] [--spec] [--json]

Targets for Int proofs
  exact       Mathematical integer algebra (default for check).
  js          Elm JavaScript with safe integer bounds and signed 32-bit //.
  eco-native  Signed 64-bit arithmetic with wrapping on overflow.
  all         Require both runtime interpretations.

Replay uses the saved interpretation unless explicitly overridden. A failure
means the proof was not verified. No target compiler is invoked.
"""


type alias Options =
    { spec : Bool, target : Maybe (Targets ()), destination : Maybe String, positional : List String }


parse : String -> Options -> List String -> Result String Options
parse command options remaining =
    case remaining of
        [] ->
            Ok { options | positional = List.reverse options.positional }

        "--spec" :: tail ->
            parse command { options | spec = True } tail

        "--json" :: tail ->
            parse command options tail

        arg :: tail ->
            if String.startsWith "--target=" arg then
                if options.target /= Nothing || command == "self-check" then
                    Err "Unexpected --target"

                else
                    case Targets.parse (String.dropLeft (String.length "--target=") arg) of
                        Ok target ->
                            parse command { options | target = Just target } tail

                        Err message ->
                            Err message

            else if arg == "--certificate" || String.startsWith "--certificate=" arg then
                let
                    args =
                        if arg == "--certificate" then
                            tail

                        else
                            String.dropLeft (String.length "--certificate=") arg :: tail
                in
                if options.destination /= Nothing || command == "replay" then
                    Err "Unexpected --certificate"

                else
                    case args of
                        path :: rest ->
                            if path == "" || String.startsWith "-" path then
                                Err "Missing --certificate filename"

                            else
                                parse command { options | destination = Just path } rest

                        [] ->
                            Err "Missing --certificate filename"

            else if String.startsWith "-" arg then
                Err ("Unknown option " ++ arg)

            else
                parse command { options | positional = arg :: options.positional } tail


start : Flags -> Step
start flags =
    case flags.args of
        [] ->
            Exit True usage

        name :: rest ->
            if List.member name [ "-h", "--help" ] then
                Exit True usage

            else
                parse name (Options False Nothing Nothing []) rest
                    |> continue (execute flags.root (List.member "--json" flags.args) name)


execute : String -> Bool -> String -> Options -> Step
execute root json name options =
    let
        finish files command =
            let
                report =
                    Main.runCommand command

                ok =
                    List.all (\r -> r.status == Proved) (Targets.items report)

                done () =
                    Exit ok
                        (if json then
                            E.encode 2 (Main.encodeReport report)

                         else
                            Targets.map (format ("elm-prove " ++ name)) report |> Targets.items |> String.join "\n"
                        )
            in
            case ( options.destination, ok ) of
                ( Just path, True ) ->
                    publish path files report done

                -- fallback-ok: Failed checks never publish. The default command only reports.
                _ ->
                    done ()

        checking self paths =
            sources paths <|
                \files ->
                    let
                        export =
                            options.destination /= Nothing
                    in
                    finish files
                        (if self then
                            CmdSelfCheck { files = files, includeCertificates = export }

                         else
                            CmdCheck { targets = Targets.check options.target, files = files, includeCertificates = export, requireSpec = options.spec }
                        )
    in
    case name of
        "check" ->
            checking False
                (if List.isEmpty options.positional then
                    [ "." ]

                 else
                    options.positional
                )

        "self-check" ->
            if List.isEmpty options.positional then
                checking True
                    (List.map ((++) root)
                        [ "/src/Prover/Graph.elm"
                        , "/src/Prover/Int64.elm"
                        , "/src/Prover/Numeric.elm"
                        , "/src/Prover/Elm.elm"
                        , "/src/Prover/Coverage.elm"
                        , "/src/Prover/Sites.elm"
                        , "/src/Prover/Spec.elm"
                        , "/src/Prover/Typing.elm"
                        , "/src/Prover/Check.elm"
                        , "/proofs/ElmProof.elm"
                        , "/proofs/CheckProof.elm"
                        ]
                    )

            else
                Error "self-check takes no positional arguments"

        "replay" ->
            case options.positional of
                [ path ] ->
                    read path (\text -> Input.bundle (Main.decodeBundle options.spec options.target) text |> continue (finish []))

                -- fallback-ok: Replay consumes one bundle.
                _ ->
                    Error "replay requires exactly one certificate bundle"

        -- fallback-ok: Unrecognized commands must fail.
        _ ->
            Error ("Unknown command " ++ name)


type alias Stat =
    { real : String, relative : String, file : Bool, directory : Bool, device : String, inode : String, mode : Int }


stat : Decoder Stat
stat =
    D.map7 Stat
        (D.field "real" D.string)
        (D.field "relative" D.string)
        (D.field "file" D.bool)
        (D.field "directory" D.bool)
        (D.field "device" D.string)
        (D.field "inode" D.string)
        (D.field "mode" D.int)


sources : List String -> (List SourceFile -> Step) -> Step
sources paths next =
    let
        skip =
            Set.fromList [ "elm-stuff", "node_modules", ".git", "dist", "tests" ]

        collect dirs seen rev pending =
            case pending of
                [] ->
                    if List.isEmpty rev then
                        Error "No Elm source files found"

                    else
                        next (List.reverse rev)

                ( explicit, path ) :: rest ->
                    let
                        visit item =
                            if item.directory && not (Set.member item.real dirs) then
                                let
                                    expand names =
                                        List.sort names
                                            |> List.filter (\n -> not (Set.member n skip))
                                            |> List.map (\n -> ( False, item.real ++ "/" ++ n ))
                                            -- scale-ok: Directory expansion resumes on a fresh list reply.
                                            |> (\children -> collect (Set.insert item.real dirs) seen rev (children ++ rest))
                                in
                                Request "list" item.real E.null (decode (D.list D.string) expand)

                            else if item.directory || (String.endsWith ".elm" path && Set.member item.real seen) then
                                -- scale-ok: This continuation runs on a fresh stat reply.
                                collect dirs seen rev rest

                            else if item.file && String.endsWith ".elm" path then
                                -- scale-ok: Each file read suspends traversal until the port replies.
                                read item.real (\text -> collect dirs (Set.insert item.real seen) (SourceFile item.relative text :: rev) rest)

                            else if explicit then
                                Error ("Expected an Elm file or directory at " ++ path)

                            else
                                -- scale-ok: Each skipped entry consumes a stat reply.
                                collect dirs seen rev rest
                    in
                    Request "stat" path E.null (decode stat visit)
    in
    collect Set.empty Set.empty [] (List.map (Tuple.pair True) paths)


publish : String -> List SourceFile -> Targets Report -> (() -> Step) -> Step
publish destination files report done =
    let
        write path =
            Main.encodeBundle files report
                |> continue (\text -> Request "publish" path (E.object [ ( "text", E.string text ), ( "mode", E.int 0x0180 ) ]) (decode (D.null ()) done))

        disjoint path target pending =
            case pending of
                [] ->
                    if Bitwise.and target.mode 0x92 == 0 then
                        Error "Certificate output is read-only"

                    else
                        Request "writable" path E.null (decode (D.null ()) (\_ -> write path))

                file :: rest ->
                    let
                        inspect source =
                            if source.device == target.device && source.inode == target.inode then
                                Error "Certificate output aliases an input or is not a file"

                            else
                                -- scale-ok: Each inode comparison resumes from a stat reply.
                                disjoint path target rest
                    in
                    Request "stat" file.path E.null (decode stat inspect)

        existing path target =
            if target.file then
                disjoint path target files

            else
                Error "Certificate output aliases an input or is not a file"

        resolved path =
            if String.endsWith ".elm" path then
                Error ("Refusing to replace Elm source " ++ destination)

            else
                Request "stat"
                    path
                    E.null
                    (\reply ->
                        case reply of
                            Err error ->
                                if error.code == "ENOENT" then
                                    write path

                                else
                                    Error error.message

                            Ok _ ->
                                decode stat (existing path) reply
                    )
    in
    Request "resolve" destination E.null (decode D.string resolved)


format : String -> Num.Target -> Report -> String
format title target report =
    let
        count predicate =
            List.length (List.filter predicate report.results)

        registered =
            count (\row -> row.kind == "registration")

        extra n label =
            if n > 0 then
                ", " ++ String.fromInt n ++ " " ++ label

            else
                ""

        headline =
            title
                ++ (case report.status of
                        Proved ->
                            ": PASS ("

                        RegisteredOnly ->
                            ": REGISTERED ("

                        Unproved ->
                            if target == Num.Exact then
                                ": FAIL ("

                            else
                                ": UNPROVED ("

                        Invalid ->
                            ": FAIL ("
                   )
                ++ String.fromInt (count .passed - registered)
                ++ "/"
                ++ String.fromInt (List.length report.results - registered)
                ++ " verified"
                ++ extra registered "registered"
                ++ extra (count .specVerified) "Spec.Theorem"
                ++ ") ["
                ++ Num.label target
                ++ "]"

        problem message =
            "  [ERROR] " ++ Input.printable message
    in
    String.join "\n" (headline :: (List.map formatRow report.results ++ List.map problem report.errors))


formatRow : Row -> String
formatRow row =
    let
        steps =
            if row.specVerified then
                ", " ++ String.fromInt row.specStepCount ++ " spec steps"

            else
                ""

        info =
            if row.kind == "registration" then
                row.message

            else if row.passed then
                "(" ++ String.fromInt row.nodeCount ++ " nodes" ++ steps ++ ")"

            else
                (if row.goal == "" then
                    ""

                 else
                    "\n          goal: " ++ Input.printable row.goal
                )
                    ++ "\n          "
                    ++ Input.printable row.message
    in
    (if row.kind == "registration" then
        "  [REGISTERED] "

     else if row.passed then
        "  [OK]   "

     else
        "  [FAIL] "
    )
        ++ Input.printable row.moduleName
        ++ "."
        ++ Input.printable row.name
        ++ " ["
        ++ Input.printable row.kind
        ++ "] "
        ++ info
