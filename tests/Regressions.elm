module Regressions exposing (cases)

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import JsonEdit as J exposing (Key(..))
import Scenario as S exposing (Report, Row, Source, proof, proofWith, source)


cases : Context -> List ( String, Task () )
cases ctx =
    let
        rows files good bad =
            S.check ctx files |> andThen (S.expectRows good bad)

        roundTrip files =
            S.roundTrip ctx files |> IO.map (always ())

        declarations =
            """
type Box a = Box a
type Void = More Void
type Growing a = Grow (Growing (List a))
type Choice a = End a | Next (Choice Int)
"""
    in
    [ ( "induction and witnesses retain the complete domain"
      , rows [ source "Other" "type Box = Leaf", source "App" inductionTypes, proofWith "import App exposing (..)" inductionClaims ]
            [ "witness" ]
            [ "tree", "closedTree", "notOnly", "empty", "foreignBox", "differentParameter" ]
      )
    , ( "induction distinguishes finite nested applications from genuinely empty families"
      , IO.all [ roundTrip [ proof (declarations ++ inhabitedClaims) ], rows [ proof (declarations ++ emptyClaims) ] [] [ "empty", "growing" ] ]
      )
    , ( "nested calls need a checked List or Maybe decomposition for the selected child", nestedCalls ctx )
    , ( "proof cases check each written obligation"
      , S.check ctx [ proof proofCases ]
            |> andThen
                (\report ->
                    IO.all
                        [ S.expectRows [ "pair", "record", "trivialProof", "conditional", "inferred", "remaining", "condition", "specialize" ] [ "falseBranches", "nested" ] report
                        , IO.each (\name -> rowHas report name .goal "case $p") [ "pair", "record" ]
                        , rowHas report "nested" .message "nested"
                        ]
                )
      )
    , ( "unsupported and ill-typed source cannot be certified", unsupported ctx )
    , ( "scope, visibility and import order", imports ctx )
    , ( "lexical bindings, projections, and recursive helpers"
      , rows [ source "App" helpers, proofWith "import App" helperClaims ]
            [ "first", "second", "copied", "alpha", "summer", "inside", "destructuredTrue", "quantifiedLet", "caseLet" ]
            [ "different", "forward", "project", "shadow", "destructuredFalse" ]
      )
    , ( "distinct tuple binders cannot fabricate descent or contradictory contract premises"
      , S.check ctx [ source "A" tupleScope, proofWith "import A" tupleClaims ]
            |> andThen
                (\report ->
                    IO.all
                        [ S.expectRows [] [ "spinGuard", "positive @ A.caller#1" ] report
                        , IO.check (S.details report) (List.any (\row -> row.kind == "measure" && String.contains "termination" row.message) report.results)
                        , rowHas report "positive @ A.caller#1" .goal "0 > 0"
                        ]
                )
      )
    , ( "strictness and operational reachability"
      , rows [ source "Loop" divergent, proofWith "import Loop exposing (..)" strictClaims ]
            [ "sum", "short" ]
            [ "cancel", "selfEq", "overflow", "forged", "unfinished", "sameLoop", "blocked", "modZero", "dynamic", "discard", "partial", "compose", "mapLoop", "update" ]
      )
    , ( "collection ordering, curried primitives and ground comparables", roundTrip [ proofWith "import Dict\nimport Set" collections ] )
    , ( "contract and measure declarations fail by name", contracts ctx )
    , ( "deferred constraints name the exact contract and measure"
      , let
            named report ( name, kind ) =
                let
                    owned message =
                        String.startsWith ("Proofs." ++ name ++ ":") message && String.contains "number" message
                in
                S.find name report.results
                    |> andThen (\r -> IO.check (S.details report) (not r.passed && r.kind == kind && owned r.message && List.member r.message report.errors))
        in
        S.check ctx [ proof "f n = n\nbad n = requires 1 (f n)\nmeasure n = terminatesBy (f n) (if 1 then n else 0)" ]
            |> andThen
                (\report ->
                    IO.all
                        [ IO.check (S.details report) (not report.ok && List.length report.results == 2)
                        , IO.each (named report) [ ( "bad", "requires" ), ( "measure", "measure" ) ]
                        ]
                )
      )
    , ( "a missing target is a failed contract even alongside a good proof"
      , S.check ctx [ proofWith "import Missing" "good = trivial\nignored : Int -> Proof\nignored n = requires True (Missing.f n)" ]
            |> andThen (\r -> IO.check (S.details r) (not r.ok && List.any (\row -> row.kind == "requires" && row.name == "ignored" && not row.passed) r.results))
      )
    , ( "guards, captures, and parameters survive contract collection", registrations ctx )
    , ( "strict arguments are inspected once, including unused arguments in recursive let groups", argumentScope ctx )
    , ( "admission retries dependencies and exports every measure goal", measures ctx )
    , ( "proof aliases and both pipe directions are discovered alongside ordinary helpers"
      , IO.all
            [ rows [ proof aliases ] [ "good", "goodPipe", "forwardPipe", "grouped" ] [ "typed", "piped" ]
            , S.expectSourceError ctx [ "no proof declarations" ] [ source "OnlyApp" "answer = 42" ]
            , S.expectSourceError ctx [ "no elm source" ] []
            ]
      )
    , ( "ordinary values cannot hide proof declarations at verification or replay", hiddenProofs ctx )
    , ( "extensible aliases require a disjoint record row and keep nested fields", extensions ctx )
    , ( "induction resolves the exact recursive argument and each child"
      , S.check ctx [ proof inductionChildren ]
            |> andThen
                (\r ->
                    IO.all [ S.expectRows [ "ends", "selfNat" ] [ "badCall" ] r, rowHas r "badCall" .message "argument position" ]
                )
      )
    , ( "arguments, implications, explicit bounds and malformed hints"
      , S.check ctx [ proof hints ]
            |> andThen
                (\r ->
                    IO.all
                        [ S.expectRows [ "ignore", "used", "imp", "useImp", "zero", "project", "constant", "specialized", "forX", "applyX", "one", "injectable" ]
                            [ "limited", "negative", "fuel", "invalid", "steps", "nonLiteral", "index" ]
                            r
                        , rowHas r "index" .message "literal"
                        ]
                )
      )
    , ( "checked arithmetic normalization and conjunctive contradictions"
      , roundTrip [ proof arithmetic ]
      )
    , ( "bounded witness and case search, duplicate and long transitive chains", search ctx )
    , ( "transparent aliases preserve structural recursion and induction", roundTrip [ source "Lib" listAlias, proofWith "import Lib" listClaim ] )
    , ( "generic constraints, record rows and nested pattern coverage", domains ctx )
    ]


rowHas : Report -> String -> (Row -> String) -> String -> Task ()
rowHas report name field expected =
    S.find name report.results |> andThen (\row -> IO.check (name ++ " " ++ field row) (String.contains (String.toLower expected) (String.toLower (field row))))


nestedCalls : Context -> Task ()
nestedCalls ctx =
    let
        definitions =
            """
type Tree = Node (List Tree)
depth tree =
    case tree of
        Node xs ->
            case xs of
                [] -> 0
                h :: t -> depth h

zero : Tree -> Proof
zero tree =
    case tree of
        Node xs ->
            case xs of
                [] -> claim (equal (depth (Node [])) 0) refl
                h :: t -> claim (equal (depth (Node (h :: t))) 0) (rewrite (zero h) refl)

type Opt = Item (Maybe Opt)

size (Item value) =
    case value of
        Nothing -> 0
        Just rest -> size rest

empty : Opt -> Proof
empty value =
    case value of
        Item opt ->
            case opt of
                Nothing -> claim (equal (size (Item Nothing)) 0) refl
                Just rest -> claim (equal (size (Item (Just rest))) 0) (rewrite (empty rest) refl)

pick (Node xs) =
    case xs of
        [] -> 0
        h :: t ->
            case t of
                [] -> 0
                next :: rest -> pick next

everyOther : Tree -> Proof
everyOther tree =
    case tree of
        Node xs ->
            case xs of
                [] -> claim (equal (pick (Node [])) 0) refl
                h :: t ->
                    case t of
                        [] -> claim (equal (pick (Node [h])) 0) refl
                        next :: rest -> claim (equal (pick (Node (h :: next :: rest))) 0) (rewrite (everyOther next) refl)
"""

        files =
            [ proof definitions ]

        corrupt data name =
            let
                change entry =
                    if entry.name /= "Proofs." ++ name then
                        Done entry

                    else
                        J.at [ Field "nodes" ] (D.list D.value) entry.certificate
                            |> andThen (J.findTag "NFinish")
                            |> andThen (\i -> J.replace [ Field "nodes", Index i ] (J.tagged "NTrueIntro" []) entry.certificate)
                            |> IO.map (\certificate -> { entry | certificate = certificate })
            in
            IO.collect change data.certificates
                |> andThen (\entries -> S.replay ctx { data | certificates = entries })
                |> andThen (\r -> IO.check ("Missing nested membership rejection for " ++ name) (not r.ok && List.isEmpty r.errors && List.map .name (List.filter (not << .passed) r.results) == [ name ]))
    in
    IO.all
        [ S.roundTrip ctx files |> andThen (\results -> IO.each (corrupt (S.bundle files results)) [ "zero", "empty", "everyOther" ])
        , S.check ctx [ proof (definitions ++ badChild) ]
            |> andThen
                (\r ->
                    IO.all [ S.expectRows [ "zero", "empty", "everyOther" ] [ "invalid" ] r, rowHas r "invalid" .message "subterm" ]
                )
        ]


unsupported : Context -> Task ()
unsupported ctx =
    let
        huge =
            String.repeat 401 "9"
    in
    IO.each (\( term, reasons ) -> S.expectSourceError ctx reasons [ proof ("bad : Proof\nbad = " ++ term) ])
        [ ( "claim (equal 1.5 2.5) refl", [ "Float literal at Proofs.bad:" ] )
        , ( "claim (equal (True + 0) True) omega", [ "type mismatch" ] )
        , ( "claim (equal 1 1) (byCases 0 refl refl)", [ "type mismatch" ] )
        , ( "claim (equal { x = 0, x = 1 } { x = 0 }) refl", [ "duplicate record" ] )
        , ( "claim (equal ((0 / 0) == (0 / 0)) True) refl", [ "unsupported.*/" ] )
        , ( "claim (evaluates (( (\\n -> n + 1), 0 ) == ( (\\n -> n + 2), 1 )) False) refl", [ "equality", "function" ] )
        , ( "claim (equal [glsl|void main(){gl_Position=vec4(1.0);}|] [glsl|void main(){gl_Position=vec4(0.0);}|]) refl", [ "GLSL" ] )
        , ( "claim (equal pi 1) refl", [ "pi" ] )
        , ( "when ((1 / 4) < (1 / 2)) (claim (equal ((1 / 4) + 1 <= (1 / 2)) True) omega)", [ "unsupported.*/" ] )
        , ( "claim (equal 9007199254740992 9007199254740993) refl", [ "exact range" ] )
        , ( "claim (equal (1 / (0 * (-1)) < 0) (1 / 0 < 0)) refl", [ "unsupported.*/" ] )
        , ( "claim (equal " ++ huge ++ " " ++ huge ++ ") refl", [ "exact range" ] )
        ]


imports : Context -> Task ()
imports ctx =
    let
        a =
            S.exposed "A" "T(..), Maybe(..), keep" "\ntype T = Ready\ntype Maybe a = Absent | Present a\nkeep = 0\nhidden = 2\n"

        b =
            source "B" """import A exposing (..)
hidden = 1
value = keep + hidden
modBy x y = 99
local = modBy 2 3
type State = Ready | Stopped
active state =
    case state of
        Ready -> True
        Stopped -> False
"""

        z =
            source "Z" "import Proof exposing (..)\nbase = claim (equal 1 1) refl"

        y =
            source "Y" "import Proof exposing (..)\nbase = claim (equal 2 2) refl"

        using =
            proofWith "import Z\nimport Y" "apply = claim (equal 1 1) (use Z.base)"
    in
    IO.all
        [ S.check ctx [ proofWith "import B" visibility, b, a ] |> andThen (S.expectRows [ "shadow", "local" ] [ "state", "none" ])
        , S.expectSourceError ctx [ "hidden" ] [ a, proofWith "import A" "private = claim (equal A.hidden 2) refl" ]
        , S.check ctx [ source "P" "import Proof\nequal _ _ = Proof.false\nbad = Proof.claim (equal 0 0) Proof.refl" ] |> andThen (S.expectRows [] [ "bad" ])
        , S.expectSourceError ctx [ "duplicate module A.*A.elm.*Again.elm" ] [ a, { a | path = "Again.elm" } ]
        , S.expectSourceError ctx [ "duplicate declaration" ] [ source "X" "a = 0\na = 1" ]
        , S.expectSourceError ctx [ "cyclic module" ] [ source "X" "import Y\nx = Y.y", source "Y" "import X\ny = X.x" ]
        , S.roundTrip ctx [ using, y, z ] |> IO.map (always ())
        , S.roundTrip ctx [ z, y, using ] |> IO.map (always ())
        , S.check ctx [ proofWith "import Z\nimport Y" "wrong = claim (equal 2 2) (use Z.base)", z, y ] |> andThen (S.expectRows [ "base", "base" ] [ "wrong" ])
        ]


contracts : Context -> Task ()
contracts ctx =
    let
        app =
            source "A" """
f i = i
pair a b = ( a, b )
pick x y = x + y
spin n = spin n
badDown n = if n <= 0 then spin n else badDown (n - 1)
caller ready = if ready then f 0 else 0
aliased n =
    let
        alias = f
    in
    alias n
partial = pair 1
unequal =
    case (1, 2) of
        (_, _) -> pick 1 2
"""

        subject =
            proofWith "import A" """
ok = claim Proof.true refl
ready = False
notCall = requires False 3
shift i = requires (i > 0) (A.f (i + 1))
repeat i = requires (i > 0) (A.pair i i)
missing i = requires True (A.pair i)
alias i = requires ready (A.f i)
pairGuard a b = requires (a > 0) (A.pair a b)
distinct a b = requires (a == b) (A.pick a b)
negateMeasure n = terminatesBy (A.spin (-n)) n
badDependency n = terminatesBy (A.badDown n) n
partialMeasure : Int -> Int -> Proof
partialMeasure n = terminatesBy (A.spin n)
"""

        rejected =
            [ "notCall", "shift", "repeat", "missing", "alias @ A.aliased", "alias @ A.caller", "pairGuard @ A.partial", "distinct @ A.unequal", "negateMeasure", "badDependency", "partialMeasure" ]

        inspect result =
            let
                found prefix predicate =
                    case List.head (List.filter (\row -> String.startsWith prefix row.name) result.results) of
                        Just r ->
                            IO.check (prefix ++ " " ++ r.goal ++ " " ++ r.message) (predicate r)

                        Nothing ->
                            Failed ("Missing " ++ prefix)
            in
            IO.all
                [ IO.check (S.details result) (List.isEmpty result.errors && not result.ok)
                , IO.each (\name -> found name (not << .passed)) rejected
                , found "ok" .passed
                , found "distinct @ A.unequal" (\r -> S.ordered [ "_w", "_w_" ] r.goal)
                , found "alias @ A.caller" (.goal >> String.contains "Proofs.ready")
                , found "partialMeasure" (.message >> String.contains "two arguments")
                , found "badDependency" (.message >> String.contains "dependencies")
                ]
    in
    S.check ctx [ app, subject ] |> andThen inspect


registrations : Context -> Task ()
registrations ctx =
    let
        files =
            [ source "A" protectedCalls, proofWith "import A" obligations ]

        inspect results =
            let
                registered =
                    List.filter (\r -> r.kind == "registration") results

                present name =
                    List.any (\r -> String.startsWith ("needed @ A." ++ name ++ "#") r.name) results
            in
            IO.all
                [ IO.check "Unexpected registered obligations" (List.sort (List.map .name registered) == [ "first", "notRecursive", "second", "unused" ])
                , IO.check "A registration has proof evidence" (List.all (\r -> not r.specVerified && r.specStepCount == 0 && r.nodeCount == 0 && r.certificate == Nothing) registered)
                , IO.check "Missing guarded caller" (List.all present [ "fwd", "earlier", "aliased", "direct", "lifted", "guarded" ])
                , IO.check "Expected three measures" (List.length (List.filter (\r -> r.kind == "measure") results) == 3)
                ]
    in
    S.roundTrip ctx files |> andThen inspect


argumentScope : Context -> Task ()
argumentScope ctx =
    let
        caller b =
            source "A"
                ("""
need : Bool -> Bool
need b = b
chain : Int -> Int
chain = identity >> (identity >> identity)
reverseChain : Int -> Int
reverseChain = identity << (identity << identity)
separate = (\\x y -> y) False ((\\x -> x) (need True))
once = $expr
recursive =
    let
        go n = if n <= 0 then 0 else let z = go 0 in z
    in
    go 1
caller =
    let
        go _ n = if n <= 0 then 0 else go True (n - 1)
        wrap m = let z = go (need $arg) m in z
    in
    wrap 1"""
                    |> String.replace "$expr" (String.repeat 23 "(\\x -> x) (" ++ "need True" ++ String.repeat 23 ")")
                    |> String.replace "$arg" b
                )

        guard =
            proofWith "import A" "guard b = requires b (A.need b)"

        shared =
            [ "guard @ A.once#2", "guard @ A.separate#3" ]

        name =
            "guard @ A.caller#1"
    in
    IO.all
        [ S.roundTrip ctx [ caller "True", guard ] |> andThen (\rows -> IO.check "Duplicated strict argument" (List.map .name rows == name :: shared))
        , S.check ctx [ caller "False", guard ] |> andThen (\r -> IO.all [ S.expectRows shared [ name ] r, rowHas r name .goal "False == True" ])
        ]


measures : Context -> Task ()
measures ctx =
    let
        files =
            [ source "A" measured, proofWith "import A" measureClaims ]

        inspect results =
            let
                measureRows =
                    List.filter (\r -> r.kind == "measure") results

                data =
                    S.bundle files results

                kept =
                    List.filter (not << String.endsWith ".downTerminates" << .name) data.certificates
            in
            IO.all
                [ IO.check "Expected four checked measure certificates" (List.length measureRows == 4 && List.all (\r -> S.verified r && r.certificate /= Nothing) measureRows)
                , S.replay ctx { data | certificates = kept } |> andThen (\r -> IO.check "Missing an exported measure" (not r.ok))
                ]
    in
    S.roundTrip ctx files |> andThen inspect


hiddenProofs : Context -> Task ()
hiddenProofs ctx =
    let
        mixed value =
            source "Mixed" ("import Proof\ngood = Proof.trivial\nhidden = " ++ value)

        reason =
            "outside a supported proof declaration"

        hidden =
            "[claim Proof.false todo]"

        reject results value =
            let
                files =
                    [ mixed value ]
            in
            IO.all
                [ S.expectSourceError ctx [ reason ] files
                , S.replay ctx (S.bundle files results) |> andThen (\r -> IO.check (S.details r) (not r.ok && String.contains reason (String.join "\n" r.errors)))
                ]
    in
    IO.all
        [ S.roundTrip ctx [ mixed "[ 1 ]" ] |> andThen (\rows -> IO.each (reject rows) [ "[ Proof.claim Proof.false Proof.todo ]", "{ nested = Proof.requires True 1 }", "Just (Proof.terminatesBy 1 1)" ])
        , S.check ctx [ proof ("bad = claim (equal " ++ hidden ++ " " ++ hidden ++ ") refl") ]
            |> andThen (\r -> IO.all [ S.expectRows [] [ "bad" ] r, rowHas r "bad" .message reason ])
        ]


extensions : Context -> Task ()
extensions ctx =
    let
        app row =
            source "Rows" (String.replace "$row" row """
type alias WithX r = { r | x : Int }
type alias WithY r = WithX { r | y : Bool }
get : WithY $row -> Int
get r = r.x""")

        nestedRow arg =
            source "Rows" (String.replace "$arg" arg """
type alias WithX r = { r | x : Int }
k : r -> WithX r -> Int
k _ a = a.x
used = (\\_ -> 0) (k $arg)""")

        boxEq payload =
            """type alias Ext r = { r | x : Int }
type Box r = Box (Ext r)
ok = claim (equal (Box $payload == Box $payload) True) refl"""
                |> String.replace "$payload" payload
    in
    IO.all
        [ S.roundTrip ctx [ app "{ z : String }", proofWith "import Rows" "ok = claim (equal (Rows.get { x = 2, y = True, z = \"\" }) 2) refl" ] |> IO.map (always ())
        , S.expectSourceError ctx [ "record row argument" ] [ app "Bool", proof "ok = trivial" ]
        , S.expectSourceError ctx [ "conflicting record fields" ] [ app "{ x : Int }", proof "ok = trivial" ]
        , S.roundTrip ctx [ nestedRow "{ y = True }", proofWith "import Rows" "ok = claim (equal Rows.used 0) refl" ] |> IO.map (always ())
        , S.expectSourceError ctx [ "invalid record row" ] [ nestedRow "1", proof "ok = trivial" ]
        , S.expectSourceError ctx [ "invalid record row" ] [ nestedRow "True", proof "ok = trivial" ]
        , S.expectSourceError ctx [ "invalid record row" ] [ nestedRow "{ x = True }", proof "ok = trivial" ]
        , S.roundTrip ctx [ proof (boxEq "{ x = 1 }") ] |> IO.map (always ())
        , S.expectSourceError ctx [ "equality" ] [ proof (boxEq "{ x = 1, f = \\n -> n }") ]
        ]


search : Context -> Task ()
search ctx =
    let
        params =
            String.toList "abcdefghij" |> List.map String.fromChar

        edges =
            List.map2 (\a b -> List.repeat 6 (a ++ " <= " ++ b)) params (List.drop 1 params) |> List.concat

        chain =
            List.foldr (\edge body -> "when (" ++ edge ++ ") (" ++ body ++ ")") "claim (equal (a <= j) True) omega" edges

        vars =
            List.map (\i -> "x" ++ String.fromInt i) (List.range 0 11)

        exists =
            List.foldr (\x body -> "Proof.exists (\\" ++ x ++ " -> " ++ body ++ ")") "Proof.false" vars

        bodyText =
            "chain " ++ String.join " " params ++ " = " ++ chain ++ "\nunsat = claim (" ++ exists ++ ") auto\n\nirrelevant : " ++ String.repeat 12 "Bool -> " ++ "Proof\nirrelevant " ++ String.join " " vars ++ " = claim (Proof.or (equal 0 1) (equal 1 1)) auto"
    in
    S.check ctx [ proof bodyText ]
        |> andThen
            (\r ->
                IO.all
                    [ S.expectRows [ "chain", "irrelevant" ] [ "unsat" ] r
                    , S.find "irrelevant" r.results |> andThen (\row -> IO.check "Unbounded case search" (row.nodeCount <= List.length vars + 3))
                    ]
            )


domains : Context -> Task ()
domains ctx =
    let
        bad =
            [ ( "bad x = bad [x]", [ "infinite type" ] )
            , ( "bad (x,y) x = x", [ "shadowing" ] )
            , ( "bad = (\\x x -> x) 1 2", [ "shadowing" ] )
            , ( "bad f = let k = f in (k 0, k False)", [ "type mismatch" ] )
            , ( "bad n =\n    let\n        wrong : a -> a\n        wrong _ = n\n    in\n    wrong", [ "local signature" ] )
            , ( "fields r = r.a + r.b\nmissing = fields { a = 1 }", [ "type mismatch" ] )
            , ( "add r = { r | b = 1 }\nmissing = add { a = 1 }", [ "type mismatch" ] )
            , ( "cmp x = x < x\nwrong = cmp True", [ "non-comparable" ] )
            , ( "cmp x = x == x\nwrong = cmp (\\x -> x)", [ "equality" ] )
            , ( "wrong = min True True", [ "non-comparable" ] )
            , ( "bad m =\n    case m of\n        Nothing -> 1\n        Just True -> 0", [ "non-exhaustive" ] )
            , ( "type Hidden = Item Unknown", [ "type declaration" ] )
            , ( "type alias Bad = List Bad", [ "type declaration" ] )
            , ( "onlyComp : comparable1 -> comparable1\nonlyComp x = x\nbad = onlyComp (\\y -> y)", [ "non-comparable" ] )
            , ( "onlyApp : appendable1 -> appendable1\nonlyApp x = x\nbad = onlyApp True", [ "appended" ] )
            , ( "onlyCA : compappend1 -> compappend1\nonlyCA x = x\nbad = onlyCA True", [ "appended" ] )
            ]
    in
    IO.all
        [ S.roundTrip ctx [ proof generic ] |> IO.map (always ())
        , IO.each (\( app, reason ) -> S.expectSourceError ctx reason [ source "A" app, proof "good = trivial" ]) bad
        , S.expectSourceError ctx [ "does not expose hidden" ] [ S.exposed "A" "one" "one = 1\nhidden = 0", proofWith "import A exposing (hidden)" "good = trivial" ]
        , S.expectSourceError ctx [ "duplicate module qualifier" ] [ source "A" "one = 1", source "B" "two = 2", proofWith "import A as Alias\nimport B as Alias" "good = trivial" ]
        ]


inductionTypes : String
inductionTypes =
    """import Other

type Tree = Node (List Tree)
type Single = Only
type Empty = More Empty
type Box = Wrap Other.Box
type Changing a = End | Change (Changing Bool)
"""


inductionClaims : String
inductionClaims =
    """
tree : Tree -> Proof
tree t =
    case t of
        Node children -> claim Proof.false auto

closedTree = claim Proof.false (use (tree (Node [])))

witness = claim (Proof.exists (\\x -> equal x Only)) auto

notOnly = claim (Proof.exists (\\x -> Proof.not (equal x Only))) auto

empty : Empty -> Proof
empty e = claim Proof.false (induct e)

foreignBox : Box -> Proof
foreignBox b = claim Proof.false (induct b)

differentParameter : Changing Int -> Proof
differentParameter c = claim Proof.false (induct c)
"""


inhabitedClaims : String
inhabitedClaims =
    """
box : Box (Box Int) -> Proof
box x = claim Proof.true (induct x)
pair : ( ( Int, Bool ), Bool ) -> Proof
pair t = claim Proof.true (induct t)
choice : Choice Void -> Proof
choice c = claim Proof.true (induct c)
"""


emptyClaims : String
emptyClaims =
    """
empty : Box (Box Void) -> Proof
empty x = claim Proof.true (induct x)
growing : Growing Bool -> Proof
growing g = claim Proof.true (induct g)
"""


proofCases : String
proofCases =
    """
falseBranches : Bool -> Proof
falseBranches b =
    case b of
        True -> claim (equal 0 1) refl
        False -> claim (equal 1 0) refl

nested : Maybe Bool -> Proof
nested m =
    case m of
        Nothing -> claim Proof.true refl
        Just True -> claim Proof.true refl
        Just False -> claim Proof.false todo

pair : ( Int, Bool ) -> Proof
pair ( x, y ) = claim (equal x x) refl

record : { x : Int } -> Proof
record { x } = claim (equal x x) refl

trivialProof = trivial
conditional b = if b then claim Proof.true refl else trivial

inferred b =
    case b of
        True -> claim (equal (not (not b)) b) refl
        False -> claim (equal (not (not b)) b) refl

remaining : Bool -> Proof
remaining b =
    case b of
        True -> claim (equal True True) refl
        other -> claim (equal other other) refl

condition : Bool -> Proof
condition b =
    case b of
        True -> when b (claim (equal b b) refl)
        False -> when b (claim (equal b b) refl)

specialize : Maybe Int -> Proof
specialize x =
    assume (equal x Nothing)
        (case x of
            Nothing -> claim (equal Nothing Nothing) refl
            Just n -> claim (equal (Just n) Nothing) impossible
        )
"""


helpers : String
helpers =
    """
f xs =
    let
        go ys =
            case ys of
                [] -> 0
                _ :: rest -> go rest
    in
    go xs

g xs =
    let
        go ys =
            case ys of
                [] -> 1
                _ :: rest -> go rest
    in
    go xs

value n =
    let
        before = later
        later = n
    in
    before

field ma =
    case ma of
        Just { x } -> x
        Nothing -> 0

copy n xs =
    case n <= 0 of
        True -> []
        False ->
            case xs of
                [] -> []
                h :: t -> h :: copy (n - 1) t

keep n = \\x -> n
keepToo valueArg = \\x -> valueArg
type Item = Été Int
unpack (Été n) = n
type Tree = Tree (Maybe Tree)
loop _ =
    (\\(Tree child) ->
        case child of
            Nothing -> 0
            Just t -> loop t
    ) (Tree (Just (Tree Nothing)))
"""


helperClaims : String
helperClaims =
    """
first = claim (equal (App.f [0]) 0) refl
second = claim (equal (App.g [1]) 1) refl
different = claim (equal (App.f []) (App.g [])) refl
forward = claim (equal (App.value 1) (App.value 2)) refl
project = claim (equal (App.field (Just { x = 1 })) (App.field (Just { x = 2 }))) refl
copied = claim (equal (App.copy 1 [4,5]) [4]) (compute 100)
alpha x = claim (equal (App.keep x) (App.keepToo x)) refl
summer = claim (evaluates (App.unpack (App.Été 9)) 9) refl
shadow = claim (equal ((\\_ -> 2) (App.loop (App.Tree Nothing))) 2) refl
inside =
    claim
        (equal
            (let
                go ys =
                    case ys of
                        [] -> 2
                        _ :: rest -> go rest
             in
             go []
            ) 2)
        refl
destructuredFalse : Int -> ( Int, Int ) -> Proof
destructuredFalse a ( x, y ) =
    claim
        (equal
            (let
                go ys =
                    case ys of
                        [] -> Tuple.second ( a, x )
                        _ :: rest -> go rest
             in
             go []
            ) a)
        refl
destructuredTrue : Int -> ( Int, Int ) -> Proof
destructuredTrue a ( x, y ) =
    claim
        (equal
            (let
                go ys =
                    case ys of
                        [] -> Tuple.second ( a, x )
                        _ :: rest -> go rest
             in
             go []
            ) x)
        refl
quantifiedLet : Proof
quantifiedLet =
    claim
        (Proof.forAll
            (\\( x, y ) ->
                equal
                    (let
                        go ys =
                            case ys of
                                [] -> x
                                _ :: rest -> go rest
                     in
                     go []
                    ) x
            ))
        refl
type Box = Box Int Int
caseLet : Box -> Proof
caseLet b =
    case b of
        Box x y ->
            claim
                (equal
                    (let
                        go ys =
                            case ys of
                                [] -> b
                                _ :: rest -> go rest
                     in
                     go []
                    ) (Box x y))
                refl
"""


tupleScope : String
tupleScope =
    """
spin (x,y) = (\\(a,b,c) -> spin (x,y)) (1,2,3)
protected n = n
caller (x,y) = (\\(a,b,c) -> protected 0) (1,2,3)
"""


tupleClaims : String
tupleClaims =
    """
spinGuard pair = terminatesBy (A.spin pair) 0
positive n = requires (n > 0) (A.protected n)
"""


divergent : String
divergent =
    """
loop : Int -> Int
loop n = 1 + loop n
begin n = loop n
type T = Two Int Int
badFn : Int -> (Int -> Int)
badFn n = badFn n
type Box = Box (Box -> Int)
run (Box k) = k (Box k)
crash : Int -> Int
crash _ = Debug.todo "crash"
type Roll = Roll (Roll -> Maybe Bool)
go (Roll f) = Maybe.andThen (identity f) (Just (Roll f))
callback = Maybe.withDefault False (Maybe.andThen (identity go) (Just (Roll go)))
"""


strictClaims : String
strictClaims =
    """
sum = claim (equal (0 + 0) 0) refl
cancel = claim (equal (loop 0 - loop 0) 0) omega
selfEq = claim (equal (loop 0 == loop 0) True) refl
overflow = claim (equal ((9007199254740991 + 2) - 2) 9007199254740991) refl
forged = claim (evaluates 0 (0 + 0)) (rewrite sum refl)
unfinished = claim (evaluates (begin 1) (loop 1)) refl
sameLoop = claim (evaluates (loop 0) (loop 0)) refl
blocked = claim (equal (Just (loop 0) == Nothing) False) refl
modZero = claim (equal ((\\_ -> 0) (modBy 0 9)) 0) refl
dynamic b = claim (equal ((\\_ -> 0) (if b then run (Box run) else 1)) 0) refl
discard = claim (equal ((\\_ -> 0) (crash 0)) 0) refl
partial = claim (evaluates ((\\_ -> 7) (Two (loop 0))) 7) refl
compose = claim (evaluates ((\\_ -> 7) (badFn 0 >> identity)) 7) refl
mapLoop = claim (equal (if callback then 0 else 0) 0) (byCases callback refl refl)
update : (() -> Int) -> { x : Int } -> Proof
update f r = claim (evaluates { r | x = f () } { x = f () }) refl
short = claim (evaluates (False && (loop 0 == 0)) False) refl
"""


collections : String
collections =
    """
dict = claim (equal (Dict.toList (Dict.insert 2 4 (Dict.singleton 1 3))) [ (1,3), (2,4) ]) refl
overwrite = claim (equal (Dict.fromList [(2,0),(1,3),(2,4)]) (Dict.fromList [(1,3),(2,4)])) refl
sets = claim (evaluates (Set.fromList [1,2] == Set.fromList [2,1]) True) refl
order = claim (equal (Set.toList (Set.fromList [3,2,1,2])) [1,2,3]) refl
fields = claim (equal { a = 1, b = 2 } { b = 2, a = 1 }) refl
pipeline = claim (equal ("abc" |> String.length) 3) refl
lengths = claim (equal (List.map String.length [ "abc" ]) [3]) refl
indexed = claim (equal (List.indexedMap (\\i v -> i + v) [3,4]) [3,5]) refl
modulo = claim (equal (List.map (modBy 3) [8]) [2]) refl
quotient = claim (evaluates (2147483648 // 2) 1073741824) refl
divisor = claim (evaluates (1 // 2147483648) 0) refl
character = claim (evaluates ('a' < 'b') True) refl
text = claim (evaluates ("aa" < "ab") True) refl
lists = claim (evaluates ([1,2,3] > [1,2]) True) refl
tuples = claim (evaluates ((1,"z") >= (1,"a")) True) refl
"""


aliases : String
aliases =
    """
type alias Lemma = Proof

helper b =
    case b of
        True -> 1
        False -> 2

good = claim (equal (helper True) 1) refl
typed : Lemma
typed = claim Proof.false todo

piped = claim Proof.false <| todo
goodPipe = claim Proof.true <| refl
forwardPipe = refl |> claim (1 |> equal 1)
grouped = (claim (equal 2 2)) (compute 0)
"""


inductionChildren : String
inductionChildren =
    """
type Tree = Leaf | Fork Tree Tree

zero tree =
    case tree of
        Leaf -> 0
        Fork l r -> zero l + zero r

ends : Tree -> Proof
ends tree =
    case tree of
        Leaf -> claim (equal (zero Leaf) 0) refl
        Fork l r ->
            claim (equal (zero (Fork l r)) 0)
                (rewrite (ends l) (rewrite (ends r) refl))

badCall : List Int -> List Int -> Proof
badCall xs ys =
    case xs of
        [] -> claim (equal [] []) refl
        h :: t -> claim (equal (h :: t) (h :: t)) (rewrite (badCall (h :: t) t) refl)

selfNat : Int -> Proof
selfNat n =
    when (0 <= n)
        (claim (equal n n) (natInduct n refl (rewrite (selfNat n) refl)))
"""


hints : String
hints =
    """
ignore _ = claim (equal 1 1) refl
used = claim (equal 1 1) (use (ignore (0 + 2)))
imp = claim (Proof.implies Proof.true Proof.true) auto
useImp = claim (Proof.implies Proof.true Proof.true) (use imp)
zero : Int -> Proof
zero n = claim (equal (n + 0) n) omega
project : { x : Int } -> Proof
project r = claim (equal (r.x + 0) r.x) (use (zero r.x))
constant n = claim (equal (n + 1) (1 + n)) omega
specialized = claim (equal ((0 + 1) + 1) (1 + (0 + 1))) (use (constant (0 + 1)))
forX x = claim (Proof.and (equal x x) (equal 1 1)) (Proof.split refl refl)
applyX = claim (Proof.and (equal (0 + 1) (0 + 1)) (equal 1 1)) (use (forX (0 + 1)))
limited = claim (equal (1 + 2) 3) (compute 0)
negative = claim (equal (1 + 2) 3) (compute -1)
fuel n = claim (equal (1 + 2) 3) (compute n)
one = claim (equal (1 + 2) 3) (compute 1)
invalid = claim Proof.true (simp [ claim Proof.false todo ])
steps = claim Proof.true (simp [ imp ])
nonLiteral list = claim Proof.true (simp list)
injectable = claim (equal (Just 1) (Just 1)) refl
index i = claim Proof.true (inject i injectable refl)
"""


arithmetic : String
arithmetic =
    """
commute b =
    claim
        (equal
            ((case b of
                True -> 1
                False -> 2
             ) + (case b of
                True -> 3
                False -> 4
             ))
            ((case b of
                True -> 3
                False -> 4
             ) + (case b of
                True -> 1
                False -> 2
             )))
        omega
cancel : Int -> Int -> Proof
cancel a b = claim (equal (1 + ((b + a) - 1)) (a + b)) omega
sub : Int -> Proof
sub x = claim (equal ((x + 0) - 0) x) omega
greater : Int -> Int -> Proof
greater x y = assume (equal (x > y) False) (claim (equal (x <= y) True) omega)
greaterEq : Int -> Int -> Proof
greaterEq x y = assume (equal (x >= y) False) (claim (equal (x < y) True) omega)
eq x = assume (equal x 1) (claim (equal (x + 1) 2) omega)
reverse x = assume (equal 1 x) (claim (equal (x + 1) 2) omega)
subterm x = assume (equal (x + 1) 2) (claim (equal ((x + 1) + 1) 3) omega)
multistep x y = assume (equal x y) (assume (equal y 1) (claim (equal (x + 1) 2) omega))
direct x = assume (equal x 1) (claim (equal x 1) omega)
succ : Int -> Proof
succ n = when (0 < n) (claim (equal (1 <= n) True) omega)
repeat n = when (0 < n) (claim (equal (0 < n) True) omega)
contradiction b = assume (Proof.and (equal b True) (equal b False)) (claim Proof.false impossible)
nested b = assume (Proof.and Proof.true (Proof.and (equal b True) (equal b False))) (claim Proof.false auto)
"""


listAlias : String
listAlias =
    """
type alias Names = List String
type Counter = Done | Next Previous
type alias Previous = Counter

size counter =
    case counter of
        Done -> 0
        Next prev -> 1 + size prev
"""


listClaim : String
listClaim =
    """
appendEmpty : Lib.Names -> Proof
appendEmpty names = claim (equal (List.append names []) names) (induct names)
size = claim (equal (Lib.size (Lib.Next Lib.Done)) 1) (compute 20)
"""


badChild : String
badChild =
    """
invalid : Tree -> Proof
invalid tree =
    case tree of
        Node xs ->
            case xs of
                [] -> claim (equal (depth (Node [])) 0) (use (invalid (Node [])))
                h :: t -> claim (equal (depth (Node (h :: t))) 0) (rewrite (invalid h) refl)
"""


visibility : String
visibility =
    """
shadow = claim (equal B.value 1) refl
local = claim (equal B.local 99) refl

state : B.State -> Proof
state s = claim (equal (B.active s) True) auto

none : Maybe Int -> Proof
none m = claim (equal (m == Nothing) False) (induct m)
"""


protectedCalls : String
protectedCalls =
    """
need : Bool -> Bool
need b = b

both x y = if x then y else False
fwd x y = if need x then y else False
earlier b =
    case b of
        False -> False
        _ -> need b
aliased b =
    case b of
        (True as yes) -> need yes
        False -> False
direct = (\\x -> need x) True
lifted b xs =
    if b then
        let
            go items =
                case items of
                    [] -> need b
                    _ :: ys -> go ys
        in
        go xs
    else
        False

guarded : Bool -> Bool -> Bool
guarded b c = if b && c then need b else False
step : Int -> Bool
step n = n <= 0 || step (n - 1)
bothStep : Int -> Bool
bothStep n = n > 0 && bothStep (n - 1)
dec n =
    case n of
        (1 as one) -> dec (one - 1)
        _ -> 0
"""


obligations : String
obligations =
    """
needed b = requires b (A.need b)
first x y = requires x (A.fwd x y)
second x y = requires y (A.fwd x y)
unused x y = requires x (A.both x y)
notRecursive x y = terminatesBy (A.both x y) 0
stepTerminates n = terminatesBy (A.step n) n
bothTerminates n = terminatesBy (A.bothStep n) n
decTerminates n = terminatesBy (A.dec n) n
"""


measured : String
measured =
    """
down : Int -> Int
down n = if 0 >= n then 0 else down (n - 1)
wrap n = n + down 0
outer : Int -> Int
outer n = if n <= 0 then 0 else outer (wrap (n - 1))
choose : Int -> Bool -> Int
choose n b = if n <= 0 then 0 else if b then choose (n - 1) False else choose (n - 1) True
"""


measureClaims : String
measureClaims =
    """
outerTerminates n = terminatesBy (A.outer n) n
downTerminates n = terminatesBy (A.down n) n
bothCalls n b = terminatesBy (A.choose n b) n
useOuter = claim (equal (A.outer 2) 0) (compute 100)
"""


generic : String
generic =
    """
same : a -> a -> Proof
same x y = claim (equal [x,y] [x,y]) refl
concrete = claim (equal [1,2] [1,2]) (use (same 1 2))

witness : a -> Proof
witness x = claim (Proof.exists (\\y -> equal x y)) auto

leq : comparable -> comparable -> Bool
leq a b = a <= b
order = claim (equal (leq "b" "a") False) refl

fields r = r.a + r.b
wide = claim (equal (fields { a = 1, b = 2, c = True }) 3) refl

pattern v =
    case v of
        Nothing -> 0
        Just (True, _) -> 1
        Just (_, False) -> 2
        Just (False, True) -> 3

complete = claim (equal (pattern (Just (False, True))) 3) refl

value n =
    let
        result = go [1,2]
        go xs =
            case xs of
                [] -> n
                _ :: rest -> 1 + go rest
    in
    result

afterClosure = claim (equal (value 1) 3) refl

localPolymorphism =
    claim
        (equal
            (let
                id : a -> a
                id x = x
             in
             (id 1, id True)
            ) (1, True))
        refl

varFirst : Int -> Proof
varFirst m = claim (equal [m, 1] [m, 1]) (use (same m 1))

listAssoc : List a -> List a -> List a -> Proof
listAssoc xs ys zs =
    case xs of
        [] -> claim (equal (List.append (List.append [] ys) zs) (List.append [] (List.append ys zs))) refl
        h :: t -> claim (equal (List.append (List.append (h :: t) ys) zs) (List.append (h :: t) (List.append ys zs))) (rewrite (listAssoc t ys zs) refl)

intAssoc : List Int -> List Int -> List Int -> Proof
intAssoc xs ys zs = claim (equal (List.append (List.append xs ys) zs) (List.append xs (List.append ys zs))) (use (listAssoc xs ys zs))

renamedAssoc : List b -> List b -> List b -> Proof
renamedAssoc xs ys zs = claim (equal (List.append (List.append xs ys) zs) (List.append xs (List.append ys zs))) (use (listAssoc xs ys zs))

pairLemma : ( a, b ) -> a -> b -> Proof
pairLemma p x y = claim (equal ( [ Tuple.first p, x ], [ Tuple.second p, y ] ) ( [ Tuple.first p, x ], [ Tuple.second p, y ] )) refl

sharedPair : c -> Proof
sharedPair z = claim (equal ( [ Tuple.first ( z, z ), z ], [ Tuple.second ( z, z ), z ] ) ( [ Tuple.first ( z, z ), z ], [ Tuple.second ( z, z ), z ] )) (use (pairLemma ( z, z ) z z))

nestedPair : c -> Proof
nestedPair z = claim (equal ( [ Tuple.first ( z, Just z ), z ], [ Tuple.second ( z, Just z ), Just z ] ) ( [ Tuple.first ( z, Just z ), z ], [ Tuple.second ( z, Just z ), Just z ] )) (use (pairLemma ( z, Just z ) z (Just z)))

id2 : a -> b -> Int
id2 _ _ = 0

indepQuant x = claim (Proof.forAll (\\y -> equal (id2 x y) 0)) refl
useIndepQuant : Proof
useIndepQuant = claim (Proof.forAll (\\y -> equal (id2 True y) 0)) (use (indepQuant True))

bothCmp : comparable1 -> comparable2 -> Bool
bothCmp a b = (a < a) && (b < b)
bothApp : appendable1 -> appendable2 -> ( appendable1, appendable2 )
bothApp a b = ( a ++ a, b ++ b )
suffixedVars : Proof
suffixedVars = claim (equal ( bothCmp 1 "a", bothApp "x" [ 1 ] ) ( False, ( "xx", [ 1, 1 ] ) )) refl
"""
