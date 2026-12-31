module Workshop.Progress exposing (Progress, Record, Status(..), begin, complete, earned, edit, encode, forLesson, merge, next, parse, status)

{-| Compatible with the original elm-prove.workshop.v1 save. A visit alone
never awards a skill. A skill completed ahead of its prerequisites starts
counting when the last prerequisite is mastered.
-}

import Dict exposing (Dict)
import Json.Decode as D
import Json.Encode as E
import Set exposing (Set)
import Workshop.Catalogue as Catalogue
import Workshop.Content exposing (Lesson)


type alias Record =
    { guided : Bool, checked : Bool, aided : Bool, solved : Bool, taskHint : Bool, entry : String }


type alias Progress =
    { lessons : Dict String Record, review : Dict String Int, last : String, branch : Int, night : Bool }


type Status
    = New
    | InProgress
    | WithHelp
    | Independent


empty : Record
empty =
    Record False False False False False ""


begin : Bool -> Progress
begin night =
    Progress Dict.empty Dict.empty (Catalogue.get 1).slug 0 night


forLesson : Lesson -> Progress -> Record
forLesson item progress =
    Dict.get item.slug progress.lessons |> Maybe.withDefault empty


edit : Lesson -> (Record -> Record) -> Progress -> Progress
edit item fn progress =
    { progress | lessons = Dict.insert item.slug (fn (forLesson item progress)) progress.lessons }


status : Lesson -> Progress -> Status
status item progress =
    let
        record =
            forLesson item progress
    in
    if record.guided && record.checked && (item.challenge == Nothing || record.solved) then
        if record.aided || record.taskHint then
            WithHelp

        else
            Independent

    else if record.guided || record.checked || record.solved then
        InProgress

    else
        New


complete : Lesson -> Progress -> Bool
complete item progress =
    List.member (status item progress) [ Independent, WithHelp ]


earned : Progress -> Set Int
earned progress =
    Catalogue.all
        |> List.foldl
            (\item seen ->
                if complete item progress && List.all (\id -> Set.member id seen) item.needs then
                    Set.insert item.number seen

                else
                    seen
            )
            Set.empty


next : Set Int -> Int -> Lesson
next done branch =
    Catalogue.route branch
        |> List.filter (\l -> not (Set.member l.number done))
        |> List.head
        |> Maybe.withDefault
            (Catalogue.get
                (if branch == 0 then
                    69

                 else
                    branch
                )
            )


recordJSON : Record -> E.Value
recordJSON item =
    E.object
        [ ( "guided", E.bool item.guided )
        , ( "checked", E.bool item.checked )
        , ( "aided", E.bool item.aided )
        , ( "solved", E.bool item.solved )
        , ( "taskHint", E.bool item.taskHint )
        , ( "entry", E.string item.entry )
        ]


encode : Progress -> E.Value
encode progress =
    E.object
        [ ( "version", E.int 1 )
        , ( "lessons", E.dict identity recordJSON progress.lessons )
        , ( "last", E.string progress.last )
        , ( "branch", E.string (Catalogue.byNumber progress.branch |> Maybe.map .slug |> Maybe.withDefault "") )
        , ( "color"
          , E.string
                (if progress.night then
                    "night"

                 else
                    "day"
                )
          )
        , ( "review", E.dict identity E.int progress.review )
        ]


optional : String -> D.Decoder a -> a -> D.Decoder a
optional name decoder fallback =
    D.oneOf [ D.field name decoder, D.succeed fallback ]


decodeRecord : D.Decoder Record
decodeRecord =
    let
        flag key =
            optional key D.bool False
    in
    D.map6 Record (flag "guided") (flag "checked") (flag "aided") (flag "solved") (flag "taskHint") (optional "entry" D.string "")


parse : Bool -> String -> Result String Progress
parse dark raw =
    let
        known key _ =
            Catalogue.bySlug key /= Nothing

        valid last =
            Catalogue.bySlug last |> Maybe.map .slug |> Maybe.withDefault (Catalogue.get 1).slug

        build version items reviews last branch color =
            if version /= 1 then
                D.fail "Different save version"

            else
                D.succeed
                    { lessons = Dict.filter known items
                    , review = Dict.filter (\k n -> known k n && abs n == 1) reviews
                    , last = valid last
                    , branch = Catalogue.bySlug branch |> Maybe.map .number |> Maybe.withDefault 0
                    , night =
                        if color == "night" then
                            True

                        else if color == "day" then
                            False

                        else
                            dark
                    }
    in
    D.map6 build
        (D.field "version" D.int)
        (D.field "lessons" (D.dict decodeRecord))
        (optional "review" (D.dict D.int) Dict.empty)
        (optional "last" D.string "")
        (optional "branch" D.string "")
        (optional "color" D.string "")
        |> D.andThen identity
        |> (\decoder -> D.decodeString decoder raw)
        |> Result.mapError (always "That file doesn’t contain workshop progress. Your current progress is unchanged.")


merge : Progress -> Progress -> Progress
merge other current =
    let
        combine a b =
            { guided = a.guided || b.guided
            , checked = a.checked || b.checked
            , aided = (a.aided || b.aided) && not ((a.checked && not a.aided) || (b.checked && not b.aided))
            , solved = a.solved || b.solved
            , taskHint = (a.taskHint || b.taskHint) && not ((a.solved && not a.taskHint) || (b.solved && not b.taskHint))
            , entry =
                if b.solved && not a.solved then
                    b.entry

                else
                    a.entry
            }

        add slug b items =
            Dict.update slug (\a -> Just (combine (Maybe.withDefault empty a) b)) items
    in
    { current | lessons = Dict.foldl add current.lessons other.lessons, review = Dict.union current.review other.review }
