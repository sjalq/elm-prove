module Course.View.Gallery exposing (view)

{-| Every picture in the course on one page, each with all of its frames laid
out, and after them one of every piece the pictures are built from.
-}

import Course.Content as Content
import Course.Figures.Sampler as Sampler
import Course.Icon as Icon
import Course.Tree as Tree
import Course.View.Figure
import Course.View.Tree as TreeView
import Html exposing (Html)
import Html.Attributes as Attr


view : Html msg
view =
    Html.div [ Attr.class "gallery" ]
        ([ Html.nav [ Attr.class "crumbs" ]
            [ Html.a [ Attr.href "#", Attr.class "crumb-home" ] [ Icon.back, Html.text "Skill tree" ] ]
         , Html.h1 [] [ Html.text "Every picture" ]
         , Html.p [ Attr.class "gallery-lede" ]
            [ Html.text "All the drawings in the course, lesson by lesson, each with every one of its frames laid out. A title takes you to its lesson." ]
         ]
            ++ List.map
                (\id ->
                    let
                        meta =
                            Tree.meta id
                    in
                    Html.section
                        [ Attr.class ("gallery-lesson " ++ TreeView.branchClass meta.branch)
                        , Attr.id ("pictures-" ++ Tree.slug id)
                        ]
                        (Html.h2 []
                            [ Html.a [ Attr.href ("#" ++ Tree.slug id) ]
                                [ Html.span [ Attr.class "gallery-icon" ] [ Icon.skill id ], Html.text meta.title ]
                            ]
                            :: List.map Course.View.Figure.laidOut (Content.figures id)
                        )
                )
                Tree.all
            ++ [ Html.section [ Attr.class "gallery-lesson", Attr.id "pictures-kit" ]
                    [ Html.h2 [] [ Html.text "What the pictures are built from" ]
                    , Course.View.Figure.laidOut Sampler.tones
                    , Course.View.Figure.laidOut Sampler.pieces
                    ]
               ]
        )
