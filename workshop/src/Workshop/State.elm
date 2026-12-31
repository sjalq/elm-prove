module Workshop.State exposing (Dialog(..), Example, Flags, Mode(..), Model, Msg(..), Page(..), Pending, Round, current, example, hash, initial, lessonUrl, lookup, page, routeTo, treeUrl)

import Dict exposing (Dict)
import File exposing (File)
import Json.Decode as D
import Set exposing (Set)
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lesson)
import Workshop.Progress as Progress exposing (Progress)
import Workshop.Proof as Proof exposing (Job, Outcome)
import Workshop.Steps as Steps


type alias Flags =
    { hash : String, dark : Bool, saved : String, storage : Bool, width : Int, seed : Int }


type Page
    = Tree Int Bool
    | Learn Int String


type Mode
    = Guided
    | Independent
    | Mixed


type Dialog
    = Closed
    | Search String
    | About String
    | Reset
    | Practice Round


type alias Round =
    { ids : List Int, index : Int, all : Bool, answer : Maybe Bool, missed : List Int }


type alias Example =
    { choice : Int, step : Int, status : Int, event : Int, symbol : Int }


type alias Pending =
    { token : Int, job : Job, accept : Proof.Report -> Proof.Stage }


type alias Model =
    { route : Page
    , progress : Progress
    , earned : Set Int
    , width : Int
    , storage : Bool
    , seed : Int
    , menu : Bool
    , dialog : Dialog
    , examples : Dict Int Example
    , clicks : Int
    , guide : Maybe Bool
    , solo : Maybe Bool
    , clue : Int
    , entry : String
    , repair : String
    , buffers : Dict Int Proof.Buffer
    , outcomes : Dict String Outcome
    , pending : Maybe Pending
    , serial : Int
    , hover : Maybe Int
    }


type Msg
    = Address String
    | Go Page
    | StudyPath Int Int
    | Jump String
    | Resize Int Int
    | Menu Bool
    | Open Dialog
    | Escape
    | Night
    | Export
    | Import
    | Picked File
    | Loaded String
    | Clear
    | StorageError ()
    | EnterNode (Maybe Int)
    | UndoClicks Int
    | SetChoice Int
    | SetStatus Int
    | SetEvent Int
    | SetSymbol Int
    | PickStep Int
    | Answer Mode Bool
    | PracticeRound Bool
    | NextReview
    | EditLab Int String
    | Preset Int Int
    | Enter String
    | Clue
    | RepairLine String
    | Run Job
    | Cancel
    | Checked { token : Int, report : D.Value, error : String }


lookup : String -> Maybe Lesson
lookup slug =
    case String.toInt slug of
        Nothing ->
            Catalogue.bySlug slug

        Just n ->
            Catalogue.byNumber n


page : String -> Page
page address =
    let
        parts =
            String.split "/"
                (String.dropLeft
                    (if String.startsWith "#" address then
                        1

                     else
                        0
                    )
                    address
                )
    in
    case parts of
        first :: rest ->
            let
                part =
                    List.head rest |> Maybe.withDefault ""
            in
            if List.member first [ "tree", "goals", "" ] then
                Tree (lookup part |> Maybe.map .number |> Maybe.withDefault 0) (List.member "from-elm" rest)

            else
                case lookup first of
                    Just item ->
                        Learn item.number
                            (if List.member part [ "lab", "check", "compare", "exercise", "repair", "evaluation", "words" ] then
                                part

                             else
                                ""
                            )

                    Nothing ->
                        Tree 0 False

        _ ->
            Tree 0 False


treeUrl : Int -> Bool -> String
treeUrl target up =
    "#tree"
        ++ (Catalogue.byNumber target |> Maybe.map (\l -> "/" ++ l.slug) |> Maybe.withDefault "")
        ++ (if up then
                "/from-elm"

            else
                ""
           )


lessonUrl : Int -> String -> String
lessonUrl id part =
    "#"
        ++ (Catalogue.get id).slug
        ++ (if part == "" then
                ""

            else
                "/" ++ part
           )


hash : Page -> String
hash route =
    case route of
        Tree target up ->
            treeUrl target up

        Learn id part ->
            lessonUrl id part


current : Model -> Lesson
current model =
    case model.route of
        Learn id _ ->
            Catalogue.get id

        Tree _ _ ->
            Catalogue.bySlug model.progress.last |> Maybe.withDefault (Catalogue.get 1)


example : Int -> Model -> Example
example n model =
    Dict.get n model.examples
        |> Maybe.withDefault
            (Example (Steps.defaultChoice n)
                0
                (if n == 31 then
                    1

                 else if n == 39 then
                    3

                 else
                    2
                )
                (if n == 35 then
                    2

                 else
                    0
                )
                0
            )


routeTo : Page -> Model -> Model
routeTo route model =
    let
        p =
            model.progress

        base =
            { model | route = route, menu = False, dialog = Closed, hover = Nothing, pending = Nothing }
    in
    case route of
        Tree _ _ ->
            base

        Learn id _ ->
            let
                item =
                    Catalogue.get id

                target =
                    case model.route of
                        Tree t _ ->
                            if t == 0 then
                                p.branch

                            else
                                t

                        Learn _ _ ->
                            p.branch

                branch =
                    if target == 0 || Set.member id (Catalogue.traceBack target) then
                        target

                    else
                        0

                moved =
                    { base | progress = { p | last = item.slug, branch = branch } }
            in
            case model.route of
                Learn previous _ ->
                    if previous == id then
                        moved

                    else
                        fresh item moved

                Tree _ _ ->
                    fresh item moved


fresh : Lesson -> Model -> Model
fresh item model =
    { model | guide = Nothing, solo = Nothing, entry = (Progress.forLesson item model.progress).entry, clue = 0 }


initial : Flags -> Model
initial flags =
    let
        p =
            Progress.parse flags.dark flags.saved |> Result.withDefault (Progress.begin flags.dark)
    in
    routeTo (page flags.hash)
        { route = Tree 0 False
        , progress = p
        , earned = Progress.earned p
        , width = flags.width
        , storage = flags.storage
        , seed = flags.seed
        , menu = False
        , dialog = Closed
        , examples = Dict.empty
        , clicks = 0
        , guide = Nothing
        , solo = Nothing
        , clue = 0
        , entry = ""
        , repair = "Just ( x, Empty )"
        , buffers = Dict.empty
        , outcomes = Dict.empty
        , pending = Nothing
        , serial = 0
        , hover = Nothing
        }
