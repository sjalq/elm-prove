module Workshop.Catalogue exposing (all, byNumber, bySlug, children, get, groups, index, roots, route, rows, traceBack)

import Dict exposing (Dict)
import Set exposing (Set)
import Workshop.Content exposing (Lesson)
import Workshop.Lessons.Certificates as Certificates
import Workshop.Lessons.EveryInput as EveryInput
import Workshop.Lessons.FirstProof as FirstProof
import Workshop.Lessons.Imports as Imports
import Workshop.Lessons.Numbers as Numbers
import Workshop.Lessons.Reading as Reading
import Workshop.Lessons.Soundness as Soundness
import Workshop.Lessons.Termination as Termination
import Workshop.Lessons.Undo as Undo
import Workshop.Lessons.Uploads as Uploads


all : List Lesson
all =
    List.concat [ Undo.lessons, EveryInput.lessons, FirstProof.lessons, Imports.lessons, Uploads.lessons, Termination.lessons, Numbers.lessons, Reading.lessons, Certificates.lessons, Soundness.lessons ]


groups : List ( String, List Lesson )
groups =
    List.map (\items -> ( List.head items |> Maybe.map .group |> Maybe.withDefault "", items )) [ Undo.lessons, EveryInput.lessons, FirstProof.lessons, Imports.lessons, Uploads.lessons, Termination.lessons, Numbers.lessons, Reading.lessons, Certificates.lessons, Soundness.lessons ]


index : Dict Int Lesson
index =
    Dict.fromList (List.map (\l -> ( l.number, l )) all)


byNumber : Int -> Maybe Lesson
byNumber n =
    Dict.get n index


bySlug : String -> Maybe Lesson
bySlug slug =
    List.filter (\l -> l.slug == slug) all |> List.head


get : Int -> Lesson
get n =
    byNumber n |> Maybe.withDefault Undo.first


children : Int -> List Lesson
children n =
    List.filter (\l -> List.member n l.needs) all


roots : List Lesson
roots =
    List.filter (\l -> List.isEmpty (children l.number)) all


traceBack : Int -> Set Int
traceBack n =
    let
        collect pending found =
            case pending of
                [] ->
                    found

                next :: rest ->
                    if Set.member next found then
                        collect rest found

                    else
                        case byNumber next of
                            Nothing ->
                                collect rest found

                            Just item ->
                                collect (item.needs ++ rest) (Set.insert next found)
    in
    collect [ n ] Set.empty


route : Int -> List Lesson
route n =
    if n == 0 then
        all

    else
        let
            ids =
                traceBack n
        in
        List.filter (\l -> Set.member l.number ids) all


{-| Each row is a prerequisite depth in the full map. Only positions live
here. The actual dependencies, including the filtered maps, come from each lesson.
-}
rows : List (List Int)
rows =
    [ [ 39, 0, 0, 48, 42, 69 ]
    , [ 34, 37, 38, 47, 41, 68 ]
    , [ 33, 36, 0, 46, 0, 67 ]
    , [ 32, 35, 28, 45, 0, 66 ]
    , [ 0, 0, 27, 44, 0, 65 ]
    , [ 0, 0, 26, 0, 0, 64 ]
    , [ 0, 0, 25, 0, 0, 63 ]
    , [ 0, 21, 0, 24, 0, 62 ]
    , [ 0, 20, 0, 0, 0, 61 ]
    , [ 31, 19, 0, 0, 0, 60 ]
    , [ 30, 18, 0, 0, 0, 59 ]
    , [ 29, 0, 0, 0, 0, 58 ]
    , [ 0, 0, 0, 0, 57, 56 ]
    , [ 0, 0, 0, 0, 50, 55 ]
    , [ 0, 0, 0, 40, 49, 54 ]
    , [ 0, 0, 0, 23, 43, 53 ]
    , [ 0, 0, 0, 22, 0, 52 ]
    , [ 0, 0, 17, 0, 0, 51 ]
    , [ 0, 0, 16, 0, 0, 0 ]
    , [ 0, 0, 15, 0, 0, 0 ]
    , [ 0, 0, 14, 0, 0, 0 ]
    , [ 0, 0, 13, 0, 0, 0 ]
    , [ 0, 0, 12, 0, 0, 0 ]
    , [ 0, 9, 0, 11, 0, 0 ]
    , [ 0, 6, 0, 10, 8, 0 ]
    , [ 0, 5, 0, 0, 7, 0 ]
    , [ 0, 0, 4, 3, 0, 0 ]
    , [ 0, 0, 2, 0, 0, 0 ]
    , [ 0, 0, 1, 0, 0, 0 ]
    ]
