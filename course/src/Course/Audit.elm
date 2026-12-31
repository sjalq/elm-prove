module Course.Audit exposing (Finding, Printout, Shape(..), Snippet, budget, findings, snippets, transcripts, wordsUsed)

{-| Everything the build checks about the course before it ships.

The lessons make promises: this proof verifies, that one fails with this
message, this goal prints like that, no word is used before it is taught.
`findings` runs the real prover over every example and lists each promise that
does not hold. An empty list is the only acceptable result.

-}

import Course.Content as Content
import Course.Engine as Engine exposing (Attack(..), Audit(..), Verdict(..))
import Course.Figure as Figure exposing (Figure)
import Course.Highlight as Highlight
import Course.Inline as Inline
import Course.Lab as Lab
import Course.Skill as Skill exposing (Block(..), Check(..), Exhibit(..), Expectation(..), Extra(..), Lab, Lesson, Pass(..), Question, SkillId(..))
import Course.Sources as Sources
import Course.Tree as Tree
import Dict exposing (Dict)
import Set exposing (Set)


type alias Finding =
    { place : String
    , problem : String
    }


{-| Code the build hands to elm-format, and how to wrap it into a module.
-}
type alias Snippet =
    { place : String
    , shape : Shape
    , code : String
    }


type Shape
    = Module
    | Declarations
    | Expression


findings : List Engine.File -> List Finding
findings repo =
    treeFindings
        ++ sourceFindings repo
        ++ List.concatMap (lessonFindings repo) Tree.all
        ++ mirrorFindings repo
        ++ positionFindings
        ++ verdictWordFindings
        ++ figureNameFindings



-- QUIZZES


{-| A learner who notices that the first option is always right stops
reading the options. Over the whole course, no position may hold the right
answer in more than half of the questions that have exactly one.
-}
positionFindings : List Finding
positionFindings =
    let
        positions =
            Tree.all
                |> List.concatMap
                    (\id ->
                        (Content.lesson id).check
                            |> Skill.questionsOf
                            |> List.filterMap
                                (\question ->
                                    case
                                        question.options
                                            |> List.indexedMap Tuple.pair
                                            |> List.filter (Tuple.second >> .correct)
                                    of
                                        [ ( index, _ ) ] ->
                                            Just index

                                        _ ->
                                            Nothing
                                )
                    )

        total =
            List.length positions
    in
    List.range 0 4
        |> List.filterMap
            (\position ->
                let
                    count =
                        positions |> List.filter ((==) position) |> List.length
                in
                if count * 2 > total then
                    Just
                        (Finding "quizzes"
                            ("the right answer is option "
                                ++ String.fromInt (position + 1)
                                ++ " in "
                                ++ String.fromInt count
                                ++ " of "
                                ++ String.fromInt total
                                ++ " single-answer questions"
                            )
                        )

                else
                    Nothing
            )


{-| The page itself writes "Right." or "Not this one." in front of an
option's explanation. An explanation that opens with its own verdict reads
"Right. Right."
-}
verdictWordFindings : List Finding
verdictWordFindings =
    Tree.all
        |> List.concatMap
            (\id ->
                (Content.lesson id).check
                    |> Skill.questionsOf
                    |> List.concatMap .options
                    |> List.filter
                        (\option ->
                            [ "Right", "Wrong", "Correct", "Incorrect", "Yes.", "Yes,", "No.", "No,", "Not quite", "Exactly" ]
                                |> List.any (\word -> String.startsWith word option.why)
                        )
                    |> List.map
                        (\option ->
                            Finding (Tree.meta id).title
                                ("the explanation \"" ++ option.why ++ "\" opens with a verdict; the page already writes one in front of it")
                        )
            )



-- THE TREE


treeFindings : List Finding
treeFindings =
    let
        row id =
            (Tree.meta id).at |> Tuple.second

        climbs =
            Tree.all
                |> List.concatMap
                    (\id ->
                        (Tree.meta id).needs
                            |> List.filter (\need -> row need >= row id)
                            |> List.map (\need -> Finding (name id) ("stands on " ++ name need ++ ", which is not drawn below it"))
                    )

        clashes =
            Tree.all
                |> List.filter (\id -> List.length (List.filter (\other -> (Tree.meta other).at == (Tree.meta id).at) Tree.all) > 1)
                |> List.map (\id -> Finding (name id) "shares its place in the tree with another skill")

        slugs =
            Tree.all
                |> List.filter (\id -> List.length (List.filter (\other -> Tree.slug other == Tree.slug id) Tree.all) > 1)
                |> List.map (\id -> Finding (name id) "shares its address with another skill")

        stranded =
            Tree.all
                |> List.filter (\id -> id /= Understand && not (List.member id (Tree.ancestors Understand)))
                |> List.map (\id -> Finding (name id) "is not something the main skill stands on")
    in
    climbs ++ clashes ++ slugs ++ stranded


name : SkillId -> String
name id =
    (Tree.meta id).title



-- THE EXAMPLE SOURCES


{-| The code under test shown in the course has to be the repo's code.
-}
sourceFindings : List Engine.File -> List Finding
sourceFindings repo =
    [ ( "examples/stack/src/Stack.elm", Sources.stack )
    , ( "examples/ledger/src/OperationLedger.elm", Sources.ledger )
    , ( "examples/merge/src/Merge.elm", Sources.merge )
    ]
        |> List.filterMap
            (\( path, copy ) ->
                case List.filter (\file -> file.path == path) repo of
                    [] ->
                        Just (Finding path "was not handed to the audit")

                    file :: _ ->
                        if file.content == copy.content then
                            Nothing

                        else
                            Just (Finding path "differs from the copy in Course.Sources")
            )


{-| Lesson proofs that restate a proof from the repo must state the very same
goal.
-}
mirrorFindings : List Engine.File -> List Finding
mirrorFindings repo =
    let
        project sources proofs =
            Engine.run Engine.Exact (sources ++ List.filter (\file -> List.member file.path proofs) repo)
                |> Lab.goalsOf

        repoGoals =
            [ ( "stack", project [ Sources.stack ] [ "examples/stack/proofs/StackProofs.elm" ] )
            , ( "ledger", project [ Sources.ledger ] [ "examples/ledger/proofs/OperationLedgerProofs.elm" ] )
            , ( "merge", project [ Sources.merge ] [ "examples/merge/proofs/MergeProofs.elm" ] )
            ]
                |> List.concatMap
                    (\( example, goals ) ->
                        goals
                            |> Dict.toList
                            |> List.map (Tuple.mapFirst (\proof -> example ++ ":" ++ proof))
                    )
                |> Dict.fromList

        labs =
            Tree.all
                |> List.concatMap Content.labs
                |> List.map (\lab -> ( lab.id, lab ))
                |> Dict.fromList
    in
    Content.mirrors
        |> List.filterMap
            (\mirror ->
                case ( Dict.get mirror.lab labs, Dict.get mirror.repo repoGoals ) of
                    ( Nothing, _ ) ->
                        Just (Finding mirror.lab "is named as a mirror but does not exist")

                    ( _, Nothing ) ->
                        Just (Finding mirror.lab ("mirrors " ++ mirror.repo ++ ", which the repo examples do not prove"))

                    ( Just lab, Just wanted ) ->
                        let
                            source =
                                if String.isEmpty lab.solution then
                                    lab.body

                                else
                                    lab.solution

                            got =
                                Engine.run Engine.Exact (Lab.files lab source)
                                    |> Lab.goalsOf
                                    |> Dict.get mirror.proof
                        in
                        if got == Just wanted then
                            Nothing

                        else
                            Just
                                (Finding mirror.lab
                                    ("`"
                                        ++ mirror.proof
                                        ++ "` should state the same goal as the repo's `"
                                        ++ mirror.repo
                                        ++ "`.\n  repo:   "
                                        ++ String.join " | " wanted
                                        ++ "\n  lesson: "
                                        ++ String.join " | " (Maybe.withDefault [ "(no such proof)" ] got)
                                    )
                                )
            )



-- ONE LESSON


lessonFindings : List Engine.File -> SkillId -> List Finding
lessonFindings repo id =
    let
        lesson =
            Content.lesson id

        labs =
            Content.labs id

        runs =
            List.map (\lab -> ( lab, labRuns lab )) labs
    in
    List.concat
        [ markFindings id lesson
        , dashFindings id lesson
        , pipeFindings id lesson
        , widthFindings id lesson
        , budgetFindings id lesson
        , pictureFindings id
        , checkFindings id lesson
        , quoteFindings repo id lesson
        , List.concatMap (\( lab, ran ) -> labFindings id lab ran) runs
        , termFindings id lesson (shownOutput lesson ++ List.concatMap (Tuple.second >> printed) runs)
        ]


place : SkillId -> String -> String
place id detail =
    name id ++ " / " ++ detail


{-| Every piece of prose in a lesson.
-}
prose : SkillId -> Lesson -> List String
prose id lesson =
    let
        meta =
            Tree.meta id
    in
    [ meta.title, meta.promise ]
        ++ explanation lesson
        ++ List.concatMap Figure.spoken (Content.figures id)
        ++ (Content.labs id |> List.concatMap (\lab -> lab.task :: lab.hints))
        ++ (Skill.questionsOf lesson.check
                |> List.concatMap (\question -> question.ask :: List.concatMap (\option -> [ option.text, option.why ]) question.options)
           )


{-| The prose of the explanation itself: what the learner reads before the
check.
-}
explanation : Lesson -> List String
explanation lesson =
    lesson.blocks
        |> List.concatMap
            (\block ->
                case block of
                    Para words ->
                        [ words ]

                    Label words ->
                        [ words ]

                    Points items ->
                        items

                    Code _ ->
                        []

                    Plain _ ->
                        []

                    Steps steps ->
                        List.map .because steps

                    Named symbol words ->
                        [ symbol, words ]

                    Compare head rows ->
                        head ++ List.concat rows

                    Quote _ _ ->
                        []

                    Transcript _ _ ->
                        []

                    Picture _ ->
                        []

                    Run _ ->
                        []
            )


{-| Every piece of code in a lesson, as the learner sees it.
-}
code : SkillId -> Lesson -> List String
code id lesson =
    written id lesson
        ++ List.concatMap Figure.written (Content.figures id)
        ++ (lesson.blocks
                |> List.filterMap
                    (\block ->
                        case block of
                            Quote _ source ->
                                Just source

                            _ ->
                                Nothing
                    )
           )


{-| The code the course wrote itself, as opposed to code it quotes from the
repository.
-}
written : SkillId -> Lesson -> List String
written id lesson =
    (lesson.blocks
        |> List.concatMap
            (\block ->
                case block of
                    Code source ->
                        [ source ]

                    Steps steps ->
                        List.map .expression steps

                    _ ->
                        []
            )
    )
        ++ (Content.labs id |> List.concatMap (\lab -> [ lab.body, lab.solution ]))
        ++ (Skill.questionsOf lesson.check |> List.filterMap sourceOf)


{-| An editor on the page is 88 columns wide inside a "Your turn" box. A
longer line would run off its edge, so the course keeps its own code inside
that, with a little to spare. Code quoted from the repository is exempt: it
keeps its own lines, and the page folds them.
-}
widest : Int
widest =
    84


widthFindings : SkillId -> Lesson -> List Finding
widthFindings id lesson =
    (written id lesson
        ++ (lesson.blocks
                |> List.filterMap
                    (\block ->
                        case block of
                            Plain text ->
                                Just text

                            _ ->
                                Nothing
                    )
           )
        ++ (Skill.questionsOf lesson.check
                |> List.filterMap
                    (\question ->
                        case question.shows of
                            Printed text ->
                                Just text

                            _ ->
                                Nothing
                    )
           )
    )
        |> List.concatMap String.lines
        |> List.filter (\line -> String.length line > widest)
        |> List.map
            (\line ->
                Finding (place id "code")
                    ("a line of "
                        ++ String.fromInt (String.length line)
                        ++ " columns, and the page fits "
                        ++ String.fromInt widest
                        ++ ": "
                        ++ String.left 60 (String.trimLeft line)
                    )
            )


sourceOf : Question -> Maybe String
sourceOf question =
    case question.shows of
        Source source ->
            Just source

        _ ->
            Nothing


{-| Text a tool printed, shown outside a live session: it can carry symbols
just as a live result can.
-}
shownOutput : Lesson -> List String
shownOutput lesson =
    (lesson.blocks
        |> List.filterMap
            (\block ->
                case block of
                    Plain text ->
                        Just text

                    Transcript _ output ->
                        Just output

                    _ ->
                        Nothing
            )
    )
        ++ (Skill.questionsOf lesson.check
                |> List.filterMap
                    (\question ->
                        case question.shows of
                            Printed text ->
                                Just text

                            _ ->
                                Nothing
                    )
           )


codeMarks : List String -> List String
codeMarks texts =
    texts
        |> List.concatMap Inline.parse
        |> List.filterMap
            (\piece ->
                case piece of
                    Inline.Code source ->
                        Just source

                    _ ->
                        Nothing
            )


outsideMarks : List String -> List String
outsideMarks texts =
    texts
        |> List.concatMap Inline.parse
        |> List.filterMap
            (\piece ->
                case piece of
                    Inline.Code _ ->
                        Nothing

                    Inline.Text words ->
                        Just words

                    Inline.Strong words ->
                        Just words

                    Inline.Emphasis words ->
                        Just words
            )


{-| Code shown as a quote from the repo has to be in the repo, word for
word.
-}
quoteFindings : List Engine.File -> SkillId -> Lesson -> List Finding
quoteFindings repo id lesson =
    lesson.blocks
        |> List.filterMap
            (\block ->
                case block of
                    Quote path source ->
                        case List.filter (\file -> file.path == path) repo of
                            [] ->
                                Just (Finding (place id "quote") (path ++ " was not handed to the audit"))

                            file :: _ ->
                                if String.contains (String.trim source) file.content then
                                    Nothing

                                else
                                    Just (Finding (place id "quote") ("this is not in " ++ path ++ " word for word: " ++ String.left 60 (String.trim source)))

                    _ ->
                        Nothing
            )


type alias Printout =
    { place : String
    , command : String
    , printed : String
    }


{-| Command output shown in a lesson, for the build to compare with what the
command really prints.
-}
transcripts : List Printout
transcripts =
    Tree.all
        |> List.concatMap
            (\id ->
                (Content.lesson id).blocks
                    |> List.filterMap
                        (\block ->
                            case block of
                                Transcript command output ->
                                    Just (Printout (place id "transcript") command (String.trim output))

                                _ ->
                                    Nothing
                        )
            )


markFindings : SkillId -> Lesson -> List Finding
markFindings id lesson =
    prose id lesson
        |> List.filter (Inline.balanced >> not)
        |> List.map (\words -> Finding (place id "prose") ("unbalanced marks in: " ++ String.left 70 words))


{-| The em dash and the en dash, by code point, so that this file does not
contain what it forbids.
-}
dashes : List String
dashes =
    [ 8212, 8211 ]
        |> List.map (Char.fromCode >> String.fromChar)


backwardPipe : String
backwardPipe =
    "<" ++ "|"


dashFindings : SkillId -> Lesson -> List Finding
dashFindings id lesson =
    (prose id lesson ++ code id lesson)
        |> List.filter (\words -> List.any (\dash -> String.contains dash words) dashes)
        |> List.map (\words -> Finding (place id "prose") ("a dash that should be a comma or a new sentence: " ++ String.left 70 words))


pipeFindings : SkillId -> Lesson -> List Finding
pipeFindings id lesson =
    (code id lesson ++ codeMarks (prose id lesson))
        |> List.filter (String.contains backwardPipe)
        |> List.map (\source -> Finding (place id "code") ("uses the backward pipe: " ++ String.left 70 source))


wordCount : List String -> Int
wordCount texts =
    texts
        |> List.map Inline.plain
        |> List.concatMap String.words
        |> List.length


{-| Lessons are meant to be read in a couple of minutes.
-}
budget : Int
budget =
    300


{-| How much of that a lesson uses.
-}
wordsUsed : Lesson -> Int
wordsUsed lesson =
    wordCount (explanation lesson)


budgetFindings : SkillId -> Lesson -> List Finding
budgetFindings id lesson =
    let
        count =
            wordsUsed lesson
    in
    if count > budget then
        [ Finding (place id "length") (String.fromInt count ++ " words of explanation; the budget is " ++ String.fromInt budget) ]

    else if List.isEmpty lesson.blocks then
        [ Finding (place id "length") "has no explanation" ]

    else
        []



-- PICTURES


{-| A picture is there to carry the idea, so its words are few: a note is one
short sentence and a caption two at most.
-}
noteLimit : Int
noteLimit =
    26


captionLimit : Int
captionLimit =
    36


pictureFindings : SkillId -> List Finding
pictureFindings id =
    case Content.figures id of
        [] ->
            [ Finding (place id "pictures") "has no picture" ]

        figures ->
            List.concatMap (figureFindings id) figures


figureFindings : SkillId -> Figure -> List Finding
figureFindings id figure =
    let
        at =
            place id ("picture " ++ figure.id)

        several =
            List.length figure.frames > 1

        long limit what text =
            if wordCount [ text ] > limit then
                [ Finding at (what ++ " of " ++ String.fromInt (wordCount [ text ]) ++ " words; the limit is " ++ String.fromInt limit ++ ": " ++ String.left 50 text) ]

            else
                []
    in
    List.concat
        [ if String.isEmpty (String.trim figure.alt) then
            [ Finding at "does not say what it shows (alt)" ]

          else
            []
        , if String.isEmpty (String.trim figure.caption) then
            [ Finding at "has no caption" ]

          else
            []
        , if List.isEmpty figure.frames || List.any (.shapes >> List.isEmpty) figure.frames then
            [ Finding at "has an empty frame" ]

          else
            []
        , if several && List.any (.note >> String.trim >> String.isEmpty) figure.frames then
            [ Finding at "has a step with no note" ]

          else
            []
        , long captionLimit "a caption" figure.caption
        , List.concatMap (.note >> long noteLimit "a note") figure.frames
        , figure.frames
            |> List.indexedMap
                (\index frame ->
                    frame.shapes
                        |> List.concatMap (spills figure.height)
                        |> List.map (\problem -> Finding at ("frame " ++ String.fromInt (index + 1) ++ ": " ++ problem))
                )
            |> List.concat
        ]


{-| A shape that runs off the canvas, or a label too long for its block. Text
is measured by counting characters: exact for code, close enough for the
rest.
-}
spills : Float -> Figure.Shape -> List String
spills height shape =
    let
        outside what left top right bottom =
            if left < 0 || top < 0 || right > Figure.width || bottom > height then
                [ what ++ " runs off the canvas" ]

            else
                []

        wide style text =
            String.lines text
                |> List.map (String.length >> toFloat)
                |> List.maximum
                |> Maybe.withDefault 0
                |> (*) (glyph style)

        span style x text =
            case style.anchor of
                Figure.Start ->
                    ( x, x + wide style text )

                Figure.Middle ->
                    ( x - wide style text / 2, x + wide style text / 2 )

                Figure.End ->
                    ( x - wide style text, x )
    in
    case shape of
        Figure.Tile x y w h style label ->
            outside ("the block \"" ++ label ++ "\"") x y (x + w) (y + h)
                ++ (if wide style label > w - 6 then
                        [ "the label \"" ++ label ++ "\" is wider than its block" ]

                    else
                        []
                   )

        Figure.Words x y style text ->
            let
                ( left, right ) =
                    span style x text
            in
            outside ("the text \"" ++ text ++ "\"") left (y - 8) right (y + 8)

        Figure.Arrow ( fx, fy ) ( tx, ty ) _ _ ->
            outside "an arrow" (min fx tx) (min fy ty) (max fx tx) (max fy ty)

        Figure.Line points _ ->
            points
                |> List.concatMap (\( x, y ) -> outside "a line" x y x y)
                |> List.take 1

        Figure.Disc x y r style label ->
            outside ("the token \"" ++ label ++ "\"") (x - r) (y - r) (x + r) (y + r)
                ++ (if wide style label > 2 * r - 2 then
                        [ "the label \"" ++ label ++ "\" is wider than its token" ]

                    else
                        []
                   )

        Figure.Badge _ x y _ ->
            outside "a mark" (x - 11) (y - 11) (x + 11) (y + 11)

        Figure.Path _ _ ->
            []

        Figure.Group shapes ->
            List.concatMap (spills height) shapes

        Figure.Moved dx dy inner ->
            case inner of
                -- A path cannot be given new coordinates, so shifting one only
                -- wraps it again. It is not measured, moved or not.
                Figure.Path _ _ ->
                    []

                _ ->
                    spills height (Figure.shift dx dy inner)

        Figure.Keyed _ inner ->
            spills height inner


{-| The width of one character, in canvas units.
-}
glyph : Figure.Style -> Float
glyph style =
    (case style.size of
        Figure.Small ->
            12

        Figure.Normal ->
            14

        Figure.Large ->
            18

        Figure.Huge ->
            28
    )
        * (case style.face of
            Figure.Mono ->
                0.6

            _ ->
                0.56
          )


{-| A figure's name is its address on the page, and what keeps track of the
step it is on.
-}
figureNameFindings : List Finding
figureNameFindings =
    let
        names =
            Tree.all
                |> List.concatMap (\id -> Content.figures id |> List.map (\figure -> ( figure.id, id )))
    in
    names
        |> List.filter (\( figure, _ ) -> List.length (List.filter (Tuple.first >> (==) figure) names) > 1)
        |> List.map (\( figure, id ) -> Finding (place id ("picture " ++ figure)) "shares its name with another picture")


checkFindings : SkillId -> Lesson -> List Finding
checkFindings id lesson =
    case lesson.check of
        Solve lab ->
            taskFindings id lab

        Answer questions ->
            questionFindings id questions

        Both lab questions ->
            taskFindings id lab ++ questionFindings id questions


taskFindings : SkillId -> Lab -> List Finding
taskFindings id lab =
    if lab.pass == Explore then
        [ Finding (place id lab.id) "is the check of its lesson but has nothing to pass" ]

    else if String.isEmpty lab.task then
        [ Finding (place id lab.id) "is the check of its lesson but has no task" ]

    else
        []


questionFindings : SkillId -> List Question -> List Finding
questionFindings id asked =
    case asked of
        [] ->
            [ Finding (place id "check") "has no questions to answer" ]

        questions ->
            questions
                |> List.indexedMap
                    (\index question ->
                        let
                            where_ =
                                place id ("question " ++ String.fromInt (index + 1))

                            right =
                                List.filter .correct question.options
                        in
                        (if List.isEmpty right then
                            [ Finding where_ "has no correct option" ]

                         else
                            []
                        )
                            ++ (if List.length question.options < 3 then
                                    [ Finding where_ "has fewer than three options" ]

                                else
                                    []
                               )
                            ++ (if List.length right == List.length question.options then
                                    [ Finding where_ "has only correct options" ]

                                else
                                    []
                               )
                            ++ (question.options
                                    |> List.filter (.why >> String.isEmpty)
                                    |> List.map (\option -> Finding where_ ("an option explains nothing: " ++ option.text))
                               )
                    )
                |> List.concat



-- LABS: WHAT THE PROVER REALLY SAYS


type alias Runs =
    { starter : Engine.Report
    , solution : Maybe Engine.Report
    }


labRuns : Lab -> Runs
labRuns lab =
    { starter = Engine.run Engine.Exact (Lab.files lab lab.body)
    , solution =
        if lab.pass == Explore then
            Nothing

        else
            Just (Engine.run Engine.Exact (Lab.files lab lab.solution))
    }


{-| Everything the prover prints for a lab: goals and messages.
-}
printed : Runs -> List String
printed runs =
    (runs.starter :: List.filterMap identity [ runs.solution ])
        |> List.concatMap
            (\report ->
                report.errors
                    ++ List.concatMap
                        (\row ->
                            case row.verdict of
                                Unproved message ->
                                    [ row.goal, message ]

                                _ ->
                                    [ row.goal ]
                        )
                        report.rows
            )


labFindings : SkillId -> Lab -> Runs -> List Finding
labFindings id lab runs =
    let
        where_ =
            place id lab.id

        said problem =
            Finding where_ problem

        refused =
            lab.expect
                |> List.any
                    (\expectation ->
                        case expectation of
                            Refuses _ ->
                                True

                            _ ->
                                False
                    )

        unexpectedErrors =
            if refused || List.isEmpty runs.starter.errors then
                []

            else
                [ said ("the starting code is refused: " ++ String.join " / " runs.starter.errors) ]

        unasserted =
            if lab.pass == Explore && List.isEmpty lab.expect then
                [ said "is a demo that asserts nothing about what the prover says" ]

            else
                []

        unstated =
            runs.starter.rows
                |> List.filter (\row -> not (List.any (mentions row.name) lab.expect) && lab.pass == Explore)
                |> List.map (\row -> said ("says nothing about `" ++ row.name ++ "`, which the prover reports"))
    in
    unexpectedErrors
        ++ unasserted
        ++ unstated
        ++ List.filterMap (expectationFinding where_ lab runs.starter) lab.expect
        ++ passFindings where_ lab runs
        ++ extraFindings where_ lab runs


mentions : String -> Expectation -> Bool
mentions rowName expectation =
    case expectation of
        Verifies proof ->
            proof == rowName

        Fails proof _ ->
            proof == rowName

        GoalIs proof _ ->
            proof == rowName

        Refuses _ ->
            False

        VerifiesOn _ proof ->
            proof == rowName

        FailsOn _ proof _ ->
            proof == rowName

        KernelSteps proof _ ->
            proof == rowName

        Nodes proof _ ->
            proof == rowName

        Unterminated _ ->
            False

        Without _ _ ->
            False

        CaughtAt _ _ ->
            False


{-| The starting code with one top-level declaration taken out. The code is
elm-format clean, so declarations are exactly the chunks between two blank
lines.
-}
without : String -> String -> String
without proof body =
    body
        |> String.split "\n\n\n"
        |> List.filter (\chunk -> not (String.startsWith (proof ++ " ") (String.trimLeft chunk)))
        |> String.join "\n\n\n"


checkNumber : Engine.Audit -> Int
checkNumber verdict =
    case verdict of
        Accepted ->
            0

        GoalMismatch ->
            1

        DoesNotExpand ->
            2

        StepRefused _ _ ->
            3

        NotClosed _ ->
            4


rowNamed : String -> Engine.Report -> Maybe Engine.Row
rowNamed proof report =
    report.rows
        |> List.filter (\row -> row.name == proof)
        |> List.head


expectationFinding : String -> Lab -> Engine.Report -> Expectation -> Maybe Finding
expectationFinding where_ lab starter expectation =
    let
        said problem =
            Just (Finding where_ problem)

        verifies report proof =
            case rowNamed proof report |> Maybe.map .verdict of
                Just (Verified _) ->
                    Nothing

                Just (Unproved message) ->
                    said ("`" ++ proof ++ "` should verify but the prover says: " ++ message)

                Just Registered ->
                    said ("`" ++ proof ++ "` should verify but is only registered")

                Nothing ->
                    said ("`" ++ proof ++ "` is not reported at all")

        fails report proof fragment =
            case rowNamed proof report |> Maybe.map .verdict of
                Just (Unproved message) ->
                    if String.contains fragment message then
                        Nothing

                    else
                        said ("`" ++ proof ++ "` fails, but not with \"" ++ fragment ++ "\". The prover says: " ++ message)

                Just _ ->
                    said ("`" ++ proof ++ "` should fail but verifies")

                Nothing ->
                    said ("`" ++ proof ++ "` is not reported at all")

        onTarget target =
            Engine.run target (Lab.files lab lab.body)
    in
    case expectation of
        Verifies proof ->
            verifies starter proof

        Fails proof fragment ->
            fails starter proof fragment

        GoalIs proof goal ->
            case rowNamed proof starter of
                Just row ->
                    if row.goal == goal then
                        Nothing

                    else
                        said ("`" ++ proof ++ "` prints the goal\n  " ++ row.goal ++ "\nnot\n  " ++ goal)

                Nothing ->
                    said ("`" ++ proof ++ "` is not reported at all")

        Refuses fragment ->
            if List.any (String.contains fragment) starter.errors then
                Nothing

            else
                said ("should be refused with \"" ++ fragment ++ "\" but the prover says: " ++ String.join " / " starter.errors)

        VerifiesOn target proof ->
            verifies (onTarget target) proof

        FailsOn target proof fragment ->
            fails (onTarget target) proof fragment

        KernelSteps proof count ->
            case rowNamed proof starter |> Maybe.map .verdict of
                Just (Verified evidence) ->
                    case Engine.trace Engine.Exact (Lab.files lab lab.body) evidence.certificate of
                        Ok steps ->
                            if List.length steps == count then
                                Nothing

                            else
                                said ("`" ++ proof ++ "` takes " ++ String.fromInt (List.length steps) ++ " kernel steps, not " ++ String.fromInt count)

                        Err reason ->
                            said ("`" ++ proof ++ "` cannot be traced: " ++ reason)

                _ ->
                    said ("`" ++ proof ++ "` has no verified certificate to trace")

        Nodes proof count ->
            case rowNamed proof starter |> Maybe.map .verdict of
                Just (Verified evidence) ->
                    if List.length evidence.certificate.nodes == count then
                        Nothing

                    else
                        said ("`" ++ proof ++ "` has " ++ String.fromInt (List.length evidence.certificate.nodes) ++ " certificate nodes, not " ++ String.fromInt count)

                _ ->
                    said ("`" ++ proof ++ "` has no verified certificate")

        Unterminated names ->
            if List.sort names == List.sort starter.unproven then
                Nothing

            else
                said ("functions not shown to terminate are [" ++ String.join ", " starter.unproven ++ "], not [" ++ String.join ", " names ++ "]")

        Without proof inner ->
            let
                trimmed =
                    without proof lab.body
            in
            if trimmed == lab.body then
                said ("there is no `" ++ proof ++ "` to take out")

            else
                expectationFinding (where_ ++ " without " ++ proof)
                    { lab | body = trimmed }
                    (Engine.run Engine.Exact (Lab.files lab trimmed))
                    inner

        CaughtAt attack check ->
            let
                first =
                    starter.rows
                        |> List.filterMap
                            (\row ->
                                case row.verdict of
                                    Verified evidence ->
                                        Just evidence

                                    _ ->
                                        Nothing
                            )
                        |> List.head
            in
            case first of
                Nothing ->
                    said "nothing verifies, so there is no certificate to doctor"

                Just evidence ->
                    case Engine.audit Engine.Exact (Lab.files lab lab.body) evidence.goal (Engine.tamper attack evidence.certificate) of
                        Ok verdict ->
                            if checkNumber verdict == check then
                                Nothing

                            else
                                said ("a doctored certificate is caught at check " ++ String.fromInt (checkNumber verdict) ++ ", not " ++ String.fromInt check)

                        Err reason ->
                            said ("tampering cannot be judged: " ++ reason)


passFindings : String -> Lab -> Runs -> List Finding
passFindings where_ lab runs =
    case runs.solution of
        Nothing ->
            []

        Just solved ->
            let
                expected =
                    Lab.goalsOf solved

                said problem =
                    Finding where_ problem
            in
            List.concat
                [ if lab.solution == lab.body then
                    [ said "has a solution identical to its starting code" ]

                  else
                    []
                , if List.isEmpty solved.errors then
                    []

                  else
                    [ said ("the solution is refused: " ++ String.join " / " solved.errors) ]
                , case Lab.judge lab expected lab.body runs.starter of
                    Just Lab.Passed ->
                        [ said "the starting code already passes" ]

                    _ ->
                        []
                , case Lab.judge lab expected lab.solution solved of
                    Just Lab.Passed ->
                        []

                    Just (Lab.NotYet reason) ->
                        [ said ("the solution does not pass: " ++ reason) ]

                    Nothing ->
                        []
                , case lab.pass of
                    StateGoal _ ->
                        []

                    _ ->
                        solved.rows
                            |> List.filterMap
                                (\row ->
                                    case row.verdict of
                                        Unproved message ->
                                            Just (said ("in the solution `" ++ row.name ++ "` is not proved: " ++ message))

                                        _ ->
                                            Nothing
                                )
                ]


extraFindings : String -> Lab -> Runs -> List Finding
extraFindings where_ lab runs =
    let
        said problem =
            Finding where_ problem

        ( source, report ) =
            case ( List.any (.verdict >> isVerified) runs.starter.rows, runs.solution ) of
                ( False, Just solved ) ->
                    ( lab.solution, solved )

                _ ->
                    ( lab.body, runs.starter )

        verified =
            report.rows
                |> List.filterMap
                    (\row ->
                        case row.verdict of
                            Verified evidence ->
                                Just ( row.name, evidence )

                            _ ->
                                Nothing
                    )

        files =
            Lab.files lab source
    in
    List.concat
        [ if List.member ShowKernelSteps lab.extras then
            verified
                |> List.filterMap
                    (\( proof, evidence ) ->
                        case Engine.trace Engine.Exact files evidence.certificate of
                            Ok _ ->
                                Nothing

                            Err reason ->
                                Just (said ("`" ++ proof ++ "` cannot be traced: " ++ reason))
                    )

          else
            []
        , if List.member Tamper lab.extras then
            case List.head verified of
                Nothing ->
                    [ said "offers tampering but nothing verifies" ]

                Just ( proof, evidence ) ->
                    [ Honest, DropLastNode, StarveFuel, SwapGoal, AssumeTheGoal, MisuseRule ]
                        |> List.filterMap
                            (\attack ->
                                case ( attack, Engine.audit Engine.Exact files evidence.goal (Engine.tamper attack evidence.certificate) ) of
                                    ( Honest, Ok Accepted ) ->
                                        Nothing

                                    ( Honest, _ ) ->
                                        Just (said ("the honest certificate of `" ++ proof ++ "` is not accepted"))

                                    ( _, Ok Accepted ) ->
                                        Just (said ("a doctored certificate of `" ++ proof ++ "` is accepted"))

                                    ( _, Err reason ) ->
                                        Just (said ("tampering with `" ++ proof ++ "` cannot be judged: " ++ reason))

                                    _ ->
                                        Nothing
                            )

          else
            []
        ]


isVerified : Engine.Verdict -> Bool
isVerified verdict =
    case verdict of
        Verified _ ->
            True

        Unproved _ ->
            False

        Registered ->
            False



-- WORDS BEFORE THEY ARE TAUGHT


type Term
    = Identifier String
    | Symbol String
    | Word String


{-| How a lesson lists what it teaches: `` `refl` `` is a name that matters
only in code, `hypothes` is a word of prose (a prefix, so it covers hypothesis
and hypotheses), and anything else, such as `∀`, is a symbol.
-}
term : String -> Term
term raw =
    if String.startsWith "`" raw then
        Identifier (raw |> String.dropLeft 1 |> String.dropRight 1)

    else if raw |> String.uncons |> Maybe.map (Tuple.first >> Char.isAlpha) |> Maybe.withDefault False then
        Word (String.toLower raw)

    else
        Symbol raw


termFindings : SkillId -> Lesson -> List String -> List Finding
termFindings id lesson proverText =
    let
        known =
            (id :: Tree.ancestors id)
                |> List.concatMap (Content.lesson >> .teaches)
                |> Set.fromList

        foreign =
            Tree.all
                |> List.filter (\other -> other /= id)
                |> List.concatMap (\other -> (Content.lesson other).teaches |> List.map (\raw -> ( raw, other )))
                |> List.filter (\( raw, _ ) -> not (Set.member raw known))

        words =
            prose id lesson

        sources =
            code id lesson

        identifiers =
            (sources ++ codeMarks words)
                |> List.concatMap Highlight.identifiers
                |> Set.fromList

        spoken =
            outsideMarks words
                |> String.join " "
                |> String.toLower

        spokenWords =
            spoken
                |> String.map
                    (\char ->
                        if Char.isAlpha char then
                            char

                        else
                            ' '
                    )
                |> String.words

        everything =
            String.join "\n" (words ++ sources ++ proverText)

        used raw =
            case term raw of
                Identifier identifier ->
                    Set.member identifier identifiers

                Symbol symbol ->
                    String.contains symbol everything

                Word word ->
                    if String.contains " " word then
                        String.contains word spoken

                    else
                        List.any (String.startsWith word) spokenWords
    in
    foreign
        |> List.filter (Tuple.first >> used)
        |> List.map
            (\( raw, teacher ) ->
                Finding (place id "vocabulary")
                    ("uses " ++ raw ++ ", which is taught in \"" ++ name teacher ++ "\", and that skill is not below this one")
            )



-- CODE FOR elm-format


snippets : List Snippet
snippets =
    Tree.all
        |> List.concatMap
            (\id ->
                let
                    lesson =
                        Content.lesson id

                    fromBlocks =
                        lesson.blocks
                            |> List.concatMap
                                (\block ->
                                    case block of
                                        Code source ->
                                            [ Snippet (place id "code block")
                                                (if String.startsWith "module " (String.trim source) then
                                                    Module

                                                 else
                                                    Declarations
                                                )
                                                (String.trim source)
                                            ]

                                        Steps steps ->
                                            steps
                                                |> List.map (\step -> Snippet (place id "evaluation step") Expression (String.trim step.expression))

                                        _ ->
                                            []
                                )

                    fromLabs =
                        Content.labs id
                            |> List.concatMap
                                (\lab ->
                                    Snippet (place id (lab.id ++ " starting code")) Module (lab.header ++ lab.body)
                                        :: (if lab.pass == Explore then
                                                []

                                            else
                                                [ Snippet (place id (lab.id ++ " solution")) Module (lab.header ++ lab.solution) ]
                                           )
                                        ++ (lab.context
                                                |> List.filter (\file -> not (List.member file [ Sources.stack, Sources.ledger, Sources.mergeWithoutComments ]))
                                                |> List.map (\file -> Snippet (place id (lab.id ++ " " ++ file.path)) Module file.content)
                                           )
                                )

                    fromQuestions =
                        Skill.questionsOf lesson.check
                            |> List.filterMap sourceOf
                            |> List.map (\source -> Snippet (place id "question code") Declarations (String.trim source))
                in
                fromBlocks ++ fromLabs ++ fromQuestions
            )
