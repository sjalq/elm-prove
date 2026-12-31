module Workshop.Icon exposing (icon, logo)

import Html exposing (Html)
import Svg
import Svg.Attributes as A


icon : String -> Int -> Html msg
icon name size =
    let
        dim =
            String.fromInt size
    in
    Svg.svg [ A.width dim, A.height dim, A.viewBox "0 0 24 24", A.fill "none", A.stroke "currentColor", A.strokeWidth "1.9", A.strokeLinecap "round", A.strokeLinejoin "round" ]
        [ Svg.path [ A.d (path name) ] [] ]


logo : Html msg
logo =
    let
        tile color d =
            Svg.path [ A.fill color, A.d d ] []
    in
    Svg.svg [ A.width "34", A.height "34", A.viewBox "0 0 36 36" ]
        [ tile "#168e89" "M2 1h29L16.5 15.5z", tile "#5268c1" "M1 3v29l14.5-14.5z", tile "#e78c31" "M3 34l9-9 9 9z", tile "#158581" "M13.5 23.5l9-9 10 10V34H24z", tile "#52b7c9" "M18 17L34 1v32z" ]


path : String -> String
path name =
    case name of
        "undo" ->
            "M4 11l5-5 M4 11l5 5 M4 11h10a6 6 0 0 1 0 12h-3"

        "search" ->
            "M17 17l4 4 M18 10a8 8 0 1 1-16 0 8 8 0 1 1 16 0"

        "tree" ->
            "M9 3h6v5H9z M2 16h6v5H2z M16 16h6v5h-6z M12 8v4H5v4 M12 12h7v4"

        "next" ->
            "M9 5l7 7-7 7"

        "prev" ->
            "M15 5l-7 7 7 7"

        "arrow" ->
            "M3 12h17m-7-7 7 7-7 7"

        "ok" ->
            "M4 12l5 5L20 6"

        "x" ->
            "M6 6l12 12 M6 18 18 6"

        "menu" ->
            "M3 6h18M3 12h18M3 18h18"

        "mix" ->
            "M3 6h3c5 0 6 12 11 12h4m-4-4 4 4-4 4M3 18h3c1.5 0 2.5-1.2 3.6-3.2 M14.4 9.2C15.5 7 16 6 18 6h3m-4-4 4 4-4 4"

        "info" ->
            "M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M12 11v5M12 7.5v.1"

        "night" ->
            "M20.9 13.8A9 9 0 0 1 10.2 3.1a9 9 0 1 0 10.7 10.7z"

        "day" ->
            "M17 12a5 5 0 1 1-10 0 5 5 0 1 1 10 0M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"

        "play" ->
            "M7 4.5v15l13-7.5z"

        "reset" ->
            "M4 9a8 8 0 1 1 0 6M4 4v5h5"

        "lab" ->
            "M8 3h8M9 3v6L3.5 19a1.5 1.5 0 0 0 1.4 2h14.2a1.5 1.5 0 0 0 1.4-2L15 9V3 M7 13h10"

        "source" ->
            "M8 5l-6 7 6 7m8-14 6 7-6 7m-5 2 3-18"

        _ ->
            ""
