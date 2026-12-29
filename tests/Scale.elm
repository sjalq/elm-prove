module Scale exposing (suite)

import Expect
import Prover.Prove as Prove
import Prover.Verification as Verification exposing (ProofResult(..))
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "Bounded source verification"
        [ test "Overlapping Boolean rows stop at covered vectors" <|
            \_ ->
                Expect.all
                    [ \_ -> accepted (overlapping 30 [])
                    , \_ -> accepted (overlapping 30 [ "True", "False" ])
                    , \_ -> refused "Non-exhaustive" (overlapping 30 [ "True" ])
                    , \_ -> refused "Redundant" (overlapping 30 [ "True", "False", "True" ])
                    , \_ -> accepted (paired 30 [ "True", "False" ])
                    , \_ -> refused "Non-exhaustive" (paired 30 [ "True" ])
                    , \_ -> refused "Redundant" (paired 30 [ "True", "False", "True" ])
                    , \_ -> refused "Pattern coverage check exceeds budget" (alternatingPairs 16)
                    ]
                    ()
        , test "Inferred pairs respect the type budget across definitions and substitutions" <|
            \_ ->
                let
                    chain use n =
                        let
                            level i =
                                "v" ++ String.fromInt i ++ " = " ++ use ("v" ++ String.fromInt (i - 1)) ++ "\n"
                        in
                        "v0 = True\n" ++ String.concat (List.map level (List.range 1 n)) ++ "p = trivial"

                    pairs =
                        chain (\v -> "(" ++ v ++ "," ++ v ++ ")")

                    nestedPairs n =
                        "dup x = (x,x)\nv = " ++ nested "dup" "True" n ++ "\np = trivial"
                in
                Expect.all
                    [ \_ -> accepted (pairs 8)
                    , \_ -> refused "type exceeds budget" (pairs 30)
                    , \_ -> accepted (nestedPairs 8)
                    , \_ -> refused "type exceeds budget" (nestedPairs 30)
                    ]
                    ()
        , test "Equality checks shared nominal fields once and still rejects a function leaf" <|
            \_ ->
                let
                    level n =
                        "type T" ++ String.fromInt n ++ " = C" ++ String.fromInt n ++ String.repeat 2 (" T" ++ String.fromInt (n - 1))

                    source leaf =
                        "type T0 = Leaf" ++ leaf ++ "\n" ++ String.join "\n" (List.map level (List.range 1 30)) ++ "\nsame : T30 -> Bool\nsame x = x == x\np = trivial"
                in
                Expect.all [ \_ -> accepted (source ""), \_ -> refused "equality is undefined" (source " (Int -> Int)") ] ()
        , test "Nested literal alternatives retain the enclosing constructor and wildcard" <|
            \_ -> accepted (branches "Just " "0" 16384 ++ "\np = trivial")
        , test "Full contract verification rejects a deep exclusion path before recursion" <|
            \_ ->
                let
                    source n =
                        "need b = b\nguard b = requires b (need b)\n"
                            ++ branches "" "need True" n
                in
                Expect.all [ \_ -> accepted (source 2), \_ -> refused "budget" (source 16384) ] ()
        , test "Induction needs an inhabited record extension with disjoint fields" <|
            \_ ->
                let
                    source row =
                        "type Holder r = WrappedRow { r | x : Int } r\np : Holder " ++ row ++ " -> Proof\np obj = claim Proof.true (induct obj)"
                in
                Expect.all [ \_ -> accepted (source "{ y : Bool }"), \_ -> refused "NInduct" (source "Bool"), \_ -> refused "NInduct" (source "{ x : Bool }") ] ()
        , test "A linear chain with repeated phantom arguments has a finite witness" <|
            \_ -> accepted (phantom 30)
        , test "Exponential row-subset inhabitation stops within the fuel budget" <|
            \_ ->
                let
                    ctors =
                        List.range 0 15
                            |> List.map (\i -> "C" ++ String.fromInt i ++ " (Blowup { r | f" ++ String.fromInt i ++ " : Int })")
                            |> String.join " | "
                in
                refused "NInduct" ("type Blowup r = " ++ ctors ++ "\np : Blowup {} -> Proof\np x = claim Proof.true (induct x)")
        , test "A large expanded alias is rejected even when unused" <|
            \_ ->
                let
                    source n =
                        "type alias Dup a = (a,a)\ntype alias Used = " ++ nested "Dup" "Int" n ++ "\np = trivial"

                    tree n =
                        let
                            level i =
                                let
                                    previous =
                                        "T" ++ String.fromInt (i - 1)
                                in
                                "type alias T" ++ String.fromInt i ++ " = (" ++ previous ++ "," ++ previous ++ ")\n"
                        in
                        "type alias T0 = Int\n" ++ String.concat (List.map level (List.range 1 n)) ++ "p = trivial"
                in
                Expect.all
                    [ \_ -> accepted (source 5)
                    , \_ -> refused "Expanded type exceeds budget" (source 28)
                    , \_ -> accepted (tree 5)
                    , \_ -> refused "Expanded type exceeds budget" (tree 18)
                    ]
                    ()
        , test "Unused immediate parameters add no quantifiers to a contract" <|
            \_ ->
                let
                    names =
                        List.range 1 255 |> List.map (\i -> "arg" ++ String.fromInt i)
                in
                accepted ("need b = b\nguard b = requires b (need b)\ncaller first second = (\\" ++ String.join " " names ++ " -> need True)" ++ String.repeat 255 " True")
        , test "Immediate applications charge shared constructor arguments before further substitution" <|
            \_ ->
                let
                    var i =
                        "x" ++ String.fromInt i

                    duplicate i body =
                        "(\\" ++ var i ++ " -> " ++ body ++ ") (Fork " ++ var (i - 1) ++ " " ++ var (i - 1) ++ ")"

                    source n =
                        "type T = Leaf | Fork T T\nneed t = t\nguard t = requires True (need t)\ncaller = (\\x0 -> "
                            ++ List.foldr duplicate ("need " ++ var n) (List.range 1 n)
                            ++ ") Leaf"
                in
                Expect.all [ \_ -> accepted (source 5), \_ -> refused "budget" (source 30) ] ()
        , test "Building a constructor delays both recursive closures" <|
            \_ ->
                let
                    value =
                        "(build [" ++ String.join "," (List.repeat 30 "0") ++ "])"
                in
                accepted
                    ("""type Tree = Leaf | Fork (() -> Tree) (() -> Tree)
build xs =
    case xs of
        [] -> Leaf
        _ :: rest -> Fork (\\() -> build rest) (\\() -> build rest)
""" ++ reflexive value)
        , test "Zero fuel suffices for reflexivity on a branching arithmetic-free graph" <|
            \_ ->
                let
                    definition n =
                        let
                            prior =
                                "f" ++ String.fromInt (n - 1)
                        in
                        "f" ++ String.fromInt n ++ " x = " ++ prior ++ " (" ++ prior ++ " x)"

                    verifyGraph expr =
                        accepted ("f0 x = x\n" ++ String.join "\n" (List.map definition (List.range 1 16)) ++ "\n" ++ reflexive expr)
                in
                Expect.all [ \_ -> verifyGraph "(f16 0)", \_ -> verifyGraph "(if True then f16 0 else 1 + 2)" ] ()
        , test "Explicit simplification cannot repeatedly duplicate a template past the ceiling" <|
            \_ ->
                let
                    source n =
                        "one = claim (equal 1 (Tuple.first (1,1))) refl\np = claim (equal 1 1) (simp [" ++ String.join "," (List.repeat n "one") ++ "])"
                in
                Expect.all [ \_ -> accepted (source 3), \_ -> refused "Rewrite exceeds" (source 30) ] ()
        , test "Concatenation accounts for the projected string payload" <|
            \_ ->
                let
                    source n =
                        "p = claim (equal (String.length " ++ nested "(\\s -> s ++ s)" "\"x\"" n ++ ") " ++ String.fromInt (2 ^ n) ++ ") (compute 82)"
                in
                Expect.all [ \_ -> accepted (source 4), \_ -> refused "budget" (source 40) ] ()
        , test "C035 term budget runs before arithmetic flag scan on let DAGs" <|
            \_ ->
                let
                    lets =
                        "x0 = Leaf" :: List.map (\i -> "x" ++ String.fromInt i ++ " = Node x" ++ String.fromInt (i - 1) ++ " x" ++ String.fromInt (i - 1)) (List.range 1 14)

                    copies =
                        "[" ++ String.join "," (List.repeat 1000 "x14") ++ "]"

                    source =
                        "type Tree = Leaf | Node Tree Tree\nbig =\n    let\n        "
                            ++ String.join "\n        " lets
                            ++ "\n    in\n    (" ++ copies ++ ", 1 + 1)\np = claim (equal big big) refl"
                in
                refused "budget" source
        , test "C036 sequential let bindings over paired records stay bounded and linear" <|
            \_ ->
                let
                    seqSource depth count =
                        let
                            pairs =
                                "r0 = { a = True }" :: List.map (\i -> "r" ++ String.fromInt i ++ " = (r" ++ String.fromInt (i - 1) ++ ", r" ++ String.fromInt (i - 1) ++ ")") (List.range 1 depth)

                            copies =
                                List.map (\i -> "k" ++ String.fromInt i ++ " = r" ++ String.fromInt depth) (List.range 1 count)
                        in
                        "f () =\n    let\n        " ++ String.join "\n        " (pairs ++ copies) ++ "\n    in\n    k" ++ String.fromInt count ++ "\np = trivial"
                in
                Expect.all [ \_ -> accepted (seqSource 6 80), \_ -> refused "budget" (seqSource 11 80) ] ()
        , test "C037 terminatesBy never narrows unannotated number functions to Int" <|
            \_ ->
                let
                    spin =
                        "spin n = if n <= 0 then 0 else if n < 1 then spin n else spin (n - 1)\nt n = terminatesBy (spin n) n"

                    idNum =
                        "idNum n = n + 0\nt n = terminatesBy (idNum n) n\np n = assume (equal (0 < idNum n) True) (claim (equal (1 <= idNum n) True) omega)"

                    good =
                        "down : Int -> Int\ndown n = if n <= 0 then 0 else down (n - 1)\nt : Int -> Proof\nt n = terminatesBy (down n) n"
                in
                Expect.all [ \_ -> refused "Cannot certify" spin, \_ -> refused "Cannot certify" idNum, \_ -> accepted good ] ()
        ]


nested : String -> String -> Int -> String
nested fn base count =
    String.repeat count ("(" ++ fn ++ " ") ++ base ++ String.repeat count ")"


reflexive : String -> String
reflexive value =
    "p = claim (equal " ++ value ++ " " ++ value ++ ") (compute 0)"


overlapping : Int -> List String -> String
overlapping arity suffixes =
    let
        arm i =
            "Flags " ++ String.repeat (i - 1) "_ " ++ "True" ++ String.repeat (arity - i) " _"

        prefix =
            List.map arm (List.range 1 arity)

        ( extra, rows ) =
            case suffixes of
                [] ->
                    ( "", List.map (\row -> row ++ " -> True") prefix ++ [ "_ -> False" ] )

                _ ->
                    ( " Bool"
                    , List.map (\row -> row ++ " True -> True") prefix
                        ++ List.map (\last -> "Flags " ++ String.repeat arity "_ " ++ last ++ " -> False") suffixes
                    )
    in
    "type Flags = Flags"
        ++ String.repeat arity " Bool"
        ++ extra
        ++ "\nselect x =\n    case x of\n        "
        ++ String.join "\n        " rows
        ++ "\np = trivial"


paired : Int -> List String -> String
paired width suffixes =
    let
        arm i b =
            "Flags " ++ String.repeat (i - 1) "_ " ++ b ++ String.repeat (width - i) " _" ++ " " ++ String.fromInt i ++ " True -> True"

        rows =
            List.concatMap (\i -> [ arm i "True", arm i "False" ]) (List.range 1 width)
                ++ List.map (\b -> "Flags " ++ String.repeat (width + 1) "_ " ++ b ++ " -> False") suffixes
    in
    "type Flags = Flags"
        ++ String.repeat width " Bool"
        ++ " Int Bool\nselect value =\n    case value of\n        "
        ++ String.join "\n        " rows
        ++ "\np = trivial"


alternatingPairs : Int -> String
alternatingPairs pairs =
    let
        arm i first second =
            "Flags "
                ++ String.repeat (2 * i) "_ "
                ++ first
                ++ " "
                ++ second
                ++ String.repeat (2 * (pairs - i - 1)) " _"
                ++ " _ -> True"

        rows =
            List.concatMap (\i -> [ arm i "True" "False", arm i "False" "True" ]) (List.range 0 (pairs - 1))
                ++ [ "Flags " ++ String.repeat (2 * pairs) "_ " ++ "True -> False"
                   , "Flags " ++ String.repeat (2 * pairs) "_ " ++ "False -> False"
                   ]
    in
    "type Flags = Flags"
        ++ String.repeat (2 * pairs + 1) " Bool"
        ++ "\nselect value =\n    case value of\n        "
        ++ String.join "\n        " rows
        ++ "\np = trivial"


branches : String -> String -> Int -> String
branches prefix fallback count =
    let
        arm i =
            "        "
                ++ prefix
                ++ String.fromInt i
                ++ " -> "
                ++ (if prefix == "" then
                        "True"

                    else
                        "1"
                   )
    in
    "select value =\n    case value of\n" ++ String.join "\n" (List.map arm (List.range 1 count)) ++ "\n        _ -> " ++ fallback ++ "\n"


phantom : Int -> String
phantom count =
    let
        name i =
            "T" ++ String.fromInt i

        definition i =
            "type " ++ name i ++ " = " ++ name i ++ " (Tag " ++ name (i - 1) ++ " " ++ name (i - 1) ++ ")"
    in
    "type Tag a b = Tag\ntype T0 = T0\n"
        ++ String.join "\n" (List.map definition (List.range 1 count))
        ++ "\np : "
        ++ name count
        ++ " -> Proof\np x = claim Proof.true (induct x)"


verify : String -> Verification.VerifyReport
verify body =
    Prove.verifyProject [ { path = "ScaleProbe.elm", content = "module ScaleProbe exposing (..)\nimport Proof exposing (..)\n" ++ body ++ "\n" } ]


failures : Verification.VerifyReport -> String
failures report =
    let
        failure row =
            case row of
                Rejected _ _ _ reason ->
                    Just reason

                _ ->
                    Nothing
    in
    String.join "\n" (report.errors ++ List.filterMap failure report.results)


accepted : String -> Expect.Expectation
accepted body =
    let
        report =
            verify body
    in
    if Verification.succeeded report && List.any verified report.results then
        Expect.pass

    else
        Expect.fail ("Expected a checked theorem. " ++ failures report)


verified : ProofResult -> Bool
verified result =
    case result of
        Verified _ ->
            True

        _ ->
            False


refused : String -> String -> Expect.Expectation
refused reason body =
    let
        report =
            verify body
    in
    if not (Verification.succeeded report) && String.contains reason (failures report) then
        Expect.pass

    else
        Expect.fail ("Expected rejection for " ++ reason ++ ". " ++ failures report)
