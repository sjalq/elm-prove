module TargetCli exposing (run)

import CliCases as Cli
import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit as Edit exposing (Key(..))
import Projects
import Scenario as S


type alias Verdict =
    { target : String, interpretation : String, status : String, report : S.Report }


verdict : D.Decoder Verdict
verdict =
    D.map4 Verdict
        (D.field "target" D.string)
        (D.field "interpretation" D.string)
        (D.field "status" D.string)
        S.reportDecoder


expect : String -> List String -> List String -> Verdict -> Task ()
expect name yes no result =
    let
        identity =
            case name of
                "js" ->
                    "elm-js-number-i32-div-v1"

                "eco-native" ->
                    "eco-native-i64-v1"

                _ ->
                    "exact-int-v1"

        status =
            if List.isEmpty no then
                "verified"

            else
                "unproved"
    in
    IO.all
        [ IO.check ("Wrong interpretation or status on " ++ name)
            (result.target == name && result.interpretation == identity && result.status == status)
        , S.expectRows yes no result.report
        ]


both : Bool -> (Verdict -> Task ()) -> (Verdict -> Task ()) -> D.Decoder (Task ())
both ok js native =
    let
        verify result name reports =
            case reports of
                [ first, second ] ->
                    IO.all
                        [ IO.check "Combined status" (result == ok && name == "all" && result == (first.report.ok && second.report.ok))
                        , js first
                        , native second
                        ]

                _ ->
                    Failed "Missing or duplicate target report"
    in
    D.map3 verify (D.field "ok" D.bool) (D.field "target" D.string) (D.field "targets" (D.list verdict))


portable : String
portable =
    """small : Proof
small = claim (equal ((20 + 2) - 2) 20) refl

self : Int -> Proof
self x = claim (equal (x - x) 0) omega

bounded : Int -> Proof
bounded x = claim (equal (((x // 1) + 2) - 2) (x // 1)) omega
"""


cancel : String
cancel =
    """cancel : Int -> Proof
cancel x = claim (equal ((x + 2) - 2) x) omega

reuse : Int -> Proof
reuse x = claim (equal ((x + 2) - 2) x) (use (cancel x))
"""


strict : String
strict =
    """square : List Int -> Int -> Int
square xs n =
    case xs of
        [] -> n - n
        _ :: tail -> square tail (n * n)

deep : List Int -> Proof
deep xs = claim (equal (square xs 2 == square xs 2) True) refl

discard : Int -> Proof
discard x = claim (equal ((\\_ -> 0) (x + 2)) 0) refl

strictLet : Int -> Proof
strictLet x = claim (equal (let _ = x + 2 in 0) 0) refl

strictCase : Int -> Proof
strictCase x = claim (equal (case Just (x + 2) of
    Just _ -> 0
    Nothing -> 1
    ) 0) refl

valid : Int -> Proof
valid x = claim (equal ((\\_ -> 0) ((x // 1) + 2)) 0) refl

add1 : Int -> Int
add1 x = x + 1

lemma : Int -> Proof
lemma x = claim (equal (identity x) (identity x)) refl
"""
        ++ strictCall "blocked" "add1 (if b then modBy n 1 else 9007199254740991)"
        ++ strictCall "neighbor" "add1 (if b then (modBy n 1 // 1) else 9007199254740990)"


strictCall : String -> String -> String
strictCall name value =
    let
        reflexive suffix term proof =
            let
                label =
                    name ++ suffix
            in
            "\n" ++ label ++ " : Bool -> Int -> Proof\n" ++ label ++ " b n = claim (equal (" ++ term ++ ") (" ++ term ++ ")) " ++ proof ++ "\n"
    in
    reflexive "" value "refl"
        ++ reflexive "Used" ("identity (" ++ value ++ ")") ("(use (lemma (" ++ value ++ ")))")
        ++ reflexive "Ignored" ("(\\_ -> 0) (" ++ value ++ ")") "refl"


nativeInstances : Bool -> String
nativeInstances typed =
    let
        sig name =
            if typed then
                name ++ " : Int -> Proof\n"

            else
                ""

        proof name left right =
            sig name ++ name ++ " x = claim (equal (" ++ left ++ ") (" ++ right ++ ")) refl\n"

        wrapSig =
            if typed then
                "wrapConst : Int\n"

            else
                ""
    in
    "sum x = x + (4294967296 * 4294967296)\n"
        ++ "choose x = if True then 4294967296 * 4294967296 else x\n"
        ++ wrapSig
        ++ "wrapConst = 4294967296 * 4294967296\n"
        ++ "eqWrap = claim (equal ((4294967296 * 4294967296) == 0) True) refl\n"
        ++ proof "direct" "x + (4294967296 * 4294967296)" "x + 0"
        ++ proof "throughCall" "sum x" "x + 0"
        ++ proof "nonzero" "(4294967295 * 4294967297) + x" "-1 + x"
        ++ proof "droppedCall" "choose x" "0"
        ++ proof "droppedIf" "if True then 4294967296 * 4294967296 else x" "0"
        ++ proof "droppedCmp" "(if True then 4294967296 * 4294967296 else x) == 0" "True"
        ++ sig "droppedEval"
        ++ "droppedEval x = claim (evaluates (if True then 4294967296 * 4294967296 else x) 0) refl\n"
        ++ sig "droppedSubst"
        ++ "droppedSubst x = claim (equal ((if True then 4294967296 * 4294967296 else x) == 0) True) (rewrite eqWrap refl)\n"
        ++ "polyConst = claim (equal wrapConst 0) refl\n"


exactOverflow : String
exactOverflow =
    """cancel : Int -> Int
cancel x = (x + 2) - 2

cancelLaw : Int -> Proof
cancelLaw x = claim (equal (cancel x) (identity x)) omega

bypass : Bool -> Int -> Proof
bypass b n =
    claim
        (equal
            (cancel (if b then modBy n 1 else identity 9007199254740991))
            (identity (if b then modBy n 1 else identity 9007199254740991))
        )
        (use (cancelLaw (if b then modBy n 1 else identity 9007199254740991)))

safeBypass : Bool -> Int -> Proof
safeBypass b n =
    claim
        (equal
            (cancel (if b then modBy n 1 else identity 5))
            (identity (if b then modBy n 1 else identity 5))
        )
        (use (cancelLaw (if b then modBy n 1 else identity 5)))

unboxCancel : Maybe Int -> Int
unboxCancel mx =
    case mx of
        Just x -> (x + 2) - 2
        Nothing -> 0

bypassBoxed : Bool -> Int -> Proof
bypassBoxed b n =
    claim
        (equal
            (unboxCancel (if b then (if modBy n 1 == 0 then Nothing else Nothing) else Just (identity 9007199254740991)))
            (unboxCancel (if b then (if modBy n 1 == 0 then Nothing else Nothing) else Just (identity 9007199254740991)))
        )
        refl

boxedRec : Maybe Int -> List () -> Int
boxedRec mx xs =
    case xs of
        [] ->
            case mx of
                Just n -> (n + 2) - 2
                Nothing -> 0
        _ :: t -> boxedRec mx t

boxedGeneral : Int -> List () -> Proof
boxedGeneral n xs =
    case xs of
        [] -> claim (equal (boxedRec (Just n) []) n) omega
        h :: t -> claim (equal (boxedRec (Just n) (h :: t)) n) (use (boxedGeneral n t))

boxedOverflow : List () -> Proof
boxedOverflow xs = claim (equal (boxedRec (Just 9007199254740991) xs) 9007199254740991) (use (boxedGeneral 9007199254740991 xs))

boxedSafe : List () -> Proof
boxedSafe xs = claim (equal (boxedRec (Just 5) xs) 5) (use (boxedGeneral 5 xs))

constRec : List () -> Int
constRec xs =
    case xs of
        [] -> (9007199254740991 + 2) - 2
        _ :: t -> constRec t

badConstRec : List () -> Proof
badConstRec xs = claim (equal (constRec xs) (constRec xs)) refl

overflowHelper : () -> Int
overflowHelper _ = (9007199254740991 + 2) - 2

helperRec : List () -> Int
helperRec xs =
    case xs of
        [] -> overflowHelper ()
        _ :: t -> helperRec t

badHelperRec : List () -> Proof
badHelperRec xs = claim (equal (helperRec xs) (helperRec xs)) refl

id1 x = identity x
id2 x = id1 x
id3 x = id2 x
id4 x = id3 x
id5 x = id4 x
id6 x = id5 x
id7 x = id6 x
id8 x = id7 x
id9 x = id8 x
id10 x = id9 x
id11 x = id10 x
id12 x = id11 x
id13 x = id12 x
id14 x = id13 x
id15 x = id14 x
id16 x = id15 x
id17 x = id16 x
id18 x = id17 x

bypassDeepId : Bool -> Int -> Proof
bypassDeepId b n =
    claim
        (equal
            (cancel (if b then modBy n 1 else id18 9007199254740991))
            (identity (if b then modBy n 1 else id18 9007199254740991))
        )
        (use (cancelLaw (if b then modBy n 1 else id18 9007199254740991)))

bypassCasePrelude2 : Maybe (List Int) -> Int -> Proof
bypassCasePrelude2 m n =
    claim
        (equal
            (cancel
                (case m of
                    Just xs -> if modBy n 1 == 0 then List.length xs else 0
                    Nothing -> 9007199254740991
                )
            )
            (identity
                (case m of
                    Just xs -> if modBy n 1 == 0 then List.length xs else 0
                    Nothing -> 9007199254740991
                )
            )
        )
        (use
            (cancelLaw
                (case m of
                    Just xs -> if modBy n 1 == 0 then List.length xs else 0
                    Nothing -> 9007199254740991
                )
            )
        )

bigThunk : () -> Int
bigThunk _ = 9007199254740991

boxCancel : (() -> Int) -> List () -> Int
boxCancel f xs =
    case xs of
        [] -> cancel (f ())
        _ :: t -> boxCancel f t

boxGeneral : (() -> Int) -> List () -> Proof
boxGeneral f xs =
    case xs of
        [] -> claim (equal (boxCancel f []) (identity (f ()))) (use (cancelLaw (f ())))
        h :: t -> claim (equal (boxCancel f (h :: t)) (identity (f ()))) (use (boxGeneral f t))

boxSafeLambda : List () -> Proof
boxSafeLambda xs = claim (equal (boxCancel (\\_ -> 5) xs) (identity ((\\_ -> 5) ()))) (use (boxGeneral (\\_ -> 5) xs))

boxBypassGlobal : List () -> Proof
boxBypassGlobal xs = claim (equal (boxCancel bigThunk xs) (identity (bigThunk ()))) (use (boxGeneral bigThunk xs))

boxBypassLambda : List () -> Proof
boxBypassLambda xs = claim (equal (boxCancel (\\_ -> 9007199254740991) xs) (identity ((\\_ -> 9007199254740991) ()))) (use (boxGeneral (\\_ -> 9007199254740991) xs))

twoPhase : Bool -> Int -> List () -> Int
twoPhase armed n xs =
    case xs of
        [] -> n
        _ :: rest -> if armed then (n + 2) - 2 else twoPhase True n rest

armedLaw : Int -> List () -> Proof
armedLaw n xs =
    case xs of
        [] -> claim (equal (twoPhase True n []) n) refl
        h :: t -> claim (equal (twoPhase True n (h :: t)) n) omega

unarmedLaw : Int -> List () -> Proof
unarmedLaw n xs =
    case xs of
        [] -> claim (equal (twoPhase False n []) n) refl
        h :: t -> claim (equal (twoPhase False n (h :: t)) n) (use (armedLaw n t))

twoPhaseSafe : List () -> Proof
twoPhaseSafe xs = claim (equal (twoPhase False 5 xs) 5) (use (unarmedLaw 5 xs))

twoPhaseBoom : List () -> Proof
twoPhaseBoom xs = claim (equal (twoPhase False 9007199254740991 xs) 9007199254740991) (use (unarmedLaw 9007199254740991 xs))

inc : Int -> List () -> Int
inc n xs =
    case xs of
        [] -> n
        _ :: rest -> inc (n + 1) rest

incSym : Int -> List () -> Proof
incSym n xs = claim (equal (inc n xs) (inc n xs)) refl

incBoom : List () -> Proof
incBoom xs = claim (equal (inc 9007199254740990 xs) (inc 9007199254740990 xs)) refl

bigRec : List () -> Int
bigRec xs =
    case xs of
        [] -> 9007199254740991
        _ :: rest -> bigRec rest

cancelRecReturn : List () -> Proof
cancelRecReturn xs = claim (equal (cancel (bigRec xs)) (cancel (bigRec xs))) refl
"""


{-| Recreate the old, fully polymorphic certificate including source,
goal and introductions. A changed source alone tests a different check.
-}
originalInstances : E.Value -> Task E.Value
originalInstances bundle =
    let
        sort =
            E.object [ ( "require", E.string "number" ), ( "variable", E.string "?0" ) ]

        change path tag _ acc =
            if List.member tag [ "FForAll", "NForAllIntro" ] then
                acc |> andThen (Edit.replace (path ++ [ Field "x", Field "sort" ]) sort)

            else
                acc
    in
    Edit.objects change bundle (Done bundle)
        |> andThen (Edit.replace [ Field "files", Index 0, Field "content" ] (E.string (S.proof (nativeInstances False)).content))


mixed : String
mixed =
    portable ++ "\n" ++ cancel ++ """

ordered : Int -> Proof
ordered x = claim (equal (x < x + 1) True) omega

native : Proof
native = claim (equal (2147483648 // 1) 2147483648) refl

narrow : Proof
narrow = claim (equal (2147483648 // 1) -2147483648) refl

asInt : Int -> Int
asInt n = n

wrapped : Proof
wrapped = claim (equal (2147483648 * 2147483648 * 4) (asInt 0)) refl

minDiv : Proof
minDiv = claim (equal ((2147483648 * 2147483648 * 2) // -1) (2147483648 * 2147483648 * 2)) refl

isNegative : Proof
isNegative = claim (equal (2147483648 * 2147483648 * 2 < 0) True) refl

zeroModulus : Proof
zeroModulus = claim (equal (modBy 0 6) 0) refl
"""


cycle3Exact : String
cycle3Exact =
    let
        dagLets =
            "t0 = DLeaf" :: List.map (\i -> "t" ++ String.fromInt i ++ " = DNode t" ++ String.fromInt (i - 1) ++ " t" ++ String.fromInt (i - 1)) (List.range 1 20)
    in
    """cancel : Int -> Int
cancel x = (x + 2) - 2

cancelLaw : Int -> Proof
cancelLaw x = claim (equal (cancel x) x) omega

delaySq : Int -> List () -> Int -> Int
delaySq phase xs n =
    case xs of
        [] -> n - n
        _ :: rest -> if phase == 0 then delaySq 1 rest n else delaySq 1 rest (n * n)

c024DelaySq : List () -> Proof
c024DelaySq xs = claim (equal (delaySq 0 xs 2 == delaySq 0 xs 2) True) refl

boxedSq : List () -> Maybe Int -> Int
boxedSq xs mn =
    case ( xs, mn ) of
        ( [], Just n ) -> n - n
        ( _ :: rest, Just n ) -> boxedSq rest (Just (n * n))
        _ -> 0

c024BoxedSq : List () -> Proof
c024BoxedSq xs = claim (equal (boxedSq xs (Just 2) == boxedSq xs (Just 2)) True) refl

countdownBoom : Bool -> Int -> List () -> Int
countdownBoom armed n xs =
    case xs of
        [] -> n
        _ :: rest -> if armed then (n + 3) - 3 else countdownBoom True (n - 1) rest

c024Countdown : List () -> Proof
c024Countdown xs = claim (equal (countdownBoom False 9007199254740991 xs) (countdownBoom False 9007199254740991 xs)) refl

applyFn : (a -> b) -> a -> b
applyFn = if True then \\f x -> f x else \\f x -> f x

c027ApplyFn : Proof
c027ApplyFn = claim (equal (applyFn cancel 9007199254740991) 9007199254740991) refl

bigExpr : List () -> Int
bigExpr xs =
    case xs of
        [] -> 9007199254740990 + 1
        _ :: rest -> bigExpr rest

c028BigExpr : List () -> Proof
c028BigExpr xs = claim (equal (cancel (bigExpr xs)) (bigExpr xs)) omega

mulBig : Int -> Int
mulBig x = (x * x + 1) - 1

smallVal : List () -> Int
smallVal xs =
    case xs of
        [] -> 100000000
        _ :: rest -> smallVal rest

c028SmallVal : List () -> Proof
c028SmallVal xs = claim (equal (mulBig (smallVal xs)) (smallVal xs * smallVal xs)) omega

type DTree = DLeaf | DNode DTree DTree

dag : List () -> DTree
dag xs =
    case xs of
        [] ->
            let
                """ ++ String.join "\n                " dagLets ++ """
            in
            t20
        _ :: rest -> dag rest

c030DagFast : List () -> Proof
c030DagFast xs = claim (equal ((\\_ -> 1 + 2) (dag xs)) 3) refl

boom : Int -> Int
boom x = (x + 9007199254740991) + 2

c032ResultMap : Proof
c032ResultMap = claim (equal (Result.map boom (Ok 0)) (Result.map boom (Ok 0))) refl

c032SortBy : Proof
c032SortBy = claim (equal (List.sortBy boom [ 0 ]) (List.sortBy boom [ 0 ])) refl

c032VarHead : ((Int -> Int) -> Int) -> Proof
c032VarHead f = claim (equal (f boom) (f boom)) refl

boxCancel : (() -> Int) -> List () -> Int
boxCancel f xs =
    case xs of
        [] -> cancel (f ())
        _ :: rest -> boxCancel f rest

c033DecoyPoison : List () -> Proof
c033DecoyPoison xs = claim (equal ( boxCancel (\\_ -> if True then 0 else 0) xs, boxCancel (\\_ -> if True then 9007199254740991 else 0) xs ) ( 0, 9007199254740991 )) omega

c034Abs : Proof
c034Abs = claim (equal (cancel (abs 9007199254740991)) (abs 9007199254740991)) (use cancelLaw)

c034Min : Proof
c034Min = claim (equal (cancel (min 9007199254740991 9007199254740991)) (min 9007199254740991 9007199254740991)) (use cancelLaw)

c034WithDefault : Proof
c034WithDefault = claim (equal (cancel (Result.withDefault 9007199254740991 (Err ()))) (Result.withDefault 9007199254740991 (Err ()))) (use cancelLaw)

c034RecordUpdate : { a : Int } -> Proof
c034RecordUpdate r = claim (equal (cancel ({ r | a = 9007199254740991 }.a)) ({ r | a = 9007199254740991 }.a)) (use cancelLaw)

c034DivZero : Int -> Proof
c034DivZero n = claim (equal (cancel (9007199254740991 + (n // 0))) (9007199254740991 + (n // 0))) (use cancelLaw)
"""


cycle3Js : String
cycle3Js =
    """add1 : Int -> Int
add1 x = x + 1

pick : (Int -> Int) -> List () -> (Int -> Int)
pick f xs =
    case xs of
        [] -> f
        _ :: rest -> pick identity rest

c026PickBare : List () -> Int -> Proof
c026PickBare xs n = claim (equal (pick add1 xs n) (pick add1 xs n)) refl

applyFn : (a -> b) -> a -> b
applyFn = if True then \\f x -> f x else \\f x -> f x

c027ApplyJs : Int -> Proof
c027ApplyJs n = claim (equal (applyFn add1 n) (applyFn add1 n)) refl

c032ResultMapJs : Result () Int -> Proof
c032ResultMapJs r = claim (equal (Result.map add1 r) (Result.map add1 r)) refl

rec : List () -> Int -> Int
rec xs n =
    case xs of
        [] -> n
        _ :: rest -> rec rest n

c039WrappedSub : List () -> Int -> Int -> Proof
c039WrappedSub xs a b = claim (equal ((((rec xs a + 0) - (rec xs b + 0)) + 1) - 1) ((rec xs a + 0) - (rec xs b + 0))) refl

c039NegSub : List () -> Int -> Int -> Proof
c039NegSub xs a b = claim (equal (((-(rec xs a)) - (-(rec xs b))) + 1) (((-(rec xs a)) - (-(rec xs b))) + 1)) refl

c039ValidSelfSub : Int -> Proof
c039ValidSelfSub x = claim (equal ((x - x) + 1) ((x - x) + 1)) refl
"""


cycle3NegZero : String
cycle3NegZero =
    """negZeroPoly x = claim (equal (x + negate 0) (x + 0)) refl
mulNegZeroPoly x = claim (equal (x + (0 * -1)) (x + 0)) refl
negZeroDirect = claim (equal (negate 0) 0) refl
negZeroAdd x = claim (equal (x + (-0)) (x + 0)) refl
negZeroInt : Int -> Proof
negZeroInt x = claim (equal (x + negate 0) (x + 0)) refl
mulNegZeroInt : Int -> Proof
mulNegZeroInt x = claim (equal (x + (0 * -1)) (x + 0)) refl
"""


run : Context -> Task ()
run ctx =
    IO.temporary (ctx.work ++ "/targets-") (suite ctx)
        |> andThen (\_ -> IO.log "Target checks passed for generation, mixed reports, reuse, versioned exports and cross-target replay.")


suite : Context -> String -> Task ()
suite ctx dir =
    let
        path =
            dir ++ "/proofs.json"

        source body =
            S.write dir [ S.proof body ]

        command args =
            Cli.command ctx dir args

        check =
            [ "check", "Proofs.elm" ]

        save target =
            check ++ [ "--certificate=" ++ path, "--target=" ++ target ]

        replay =
            [ "replay", path ]

        runJson code args decode =
            IO.run code (command (args ++ [ "--spec", "--json" ]))
                |> andThen (.stdout >> IO.json decode)
                |> andThen identity
                |> IO.label (String.join " " args)

        single code args inspect =
            runJson code args (D.map inspect verdict)

        stable =
            [ "small", "bounded", "self" ]

        cancellation =
            [ "cancel", "reuse" ]

        allPass =
            both True (expect "js" stable []) (expect "eco-native" stable [])

        instances =
            [ "direct", "throughCall", "nonzero", "droppedCall", "droppedIf", "droppedCmp", "droppedEval", "droppedSubst", "polyConst" ]

        rejectedInstances result =
            IO.all
                [ expect "eco-native" [ "eqWrap" ] instances result
                , IO.check (S.details result.report) (List.all (\row -> row.passed || String.contains "NForAllIntro" row.message || String.contains "Check.accept rejected" row.message) result.report.results)
                ]

        nativeOnly =
            [ "native", "wrapped", "minDiv", "isNegative", "zeroModulus" ]

        strictFailures =
            [ "deep", "discard", "strictLet", "strictCase", "blocked", "blockedUsed", "blockedIgnored" ]

        strictPasses =
            [ "valid", "lemma", "neighbor", "neighborUsed", "neighborIgnored" ]

        accepted =
            expect "eco-native" (strictPasses ++ strictFailures) []

        strictJs =
            \result ->
                IO.all
                    [ expect "js" strictPasses strictFailures result
                    , IO.check (S.details result.report)
                        (List.all (\row -> row.passed || String.contains "safe integer bounds" row.message) result.report.results)
                    ]

        registration name result =
            case result.report.results of
                [ row ] ->
                    IO.check "A registration cannot certify a target"
                        (result.target
                            == name
                            && result.status
                            == "registered"
                            && not result.report.ok
                            && List.isEmpty result.report.errors
                            && row.kind
                            == "registration"
                            && row.name
                            == "guard"
                            && row.nodeCount
                            == 0
                            && row.specStepCount
                            == 0
                            && not row.specVerified
                            && row.certificate
                            == Nothing
                        )

                _ ->
                    Failed "Expected the registered contract"

        measured =
            both False
                (expect "js" ("narrow" :: stable) ("ordered" :: cancellation ++ nativeOnly))
                (expect "eco-native" (stable ++ cancellation ++ nativeOnly) [ "ordered", "narrow" ])

        unchanged text =
            IO.read path |> andThen (\after -> IO.check "Partial result was published" (after == text))

        tamper raw =
            let
                reject change =
                    change
                        |> andThen (E.encode 0 >> IO.write path)
                        |> andThen (\_ -> Cli.failure ctx dir replay [ "interpretation", "certificates", "list" ])

                changedFile =
                    Edit.replace [ Field "files", Index 0, Field "content" ] (E.string (S.proof (String.replace "20) refl" "21) refl" portable)).content) raw
            in
            IO.all
                [ reject (Edit.drop [] "interpretation" raw)
                , reject (Edit.replace [ Field "interpretation" ] (E.string "unknown") raw)
                , reject (Edit.drop [ Field "targets", Index 1 ] "certificates" raw)
                , changedFile
                    |> andThen (E.encode 0 >> IO.write path)
                    |> andThen (\_ -> runJson 1 replay (both False (expect "js" [ "bounded", "self" ] [ "small" ]) (expect "eco-native" [ "bounded", "self" ] [ "small" ])))
                ]

        dual =
            [ "--target=all" ]
    in
    IO.all
        [ Projects.manifest ctx.tests dir
        , IO.copy (ctx.root ++ "/library/src/Proof.elm") (dir ++ "/Proof.elm")
        , source mixed
        , IO.compile dir "Proofs.elm" "/dev/null"
        , IO.write path "preserve"
        , runJson 1 (save "all") measured
        , unchanged "preserve"
        , IO.run 1 (command (check ++ dual)) |> andThen (\result -> IO.check result.stdout (List.all (\s -> String.contains s result.stdout) [ "js (", "eco-native (", "UNPROVED", "signed order", "safe integer bounds" ]))
        , IO.worker ctx (E.object [ ( "command", E.string "check" ), ( "target", E.string "all" ), ( "files", S.encodeFiles [ S.proof mixed ] ), ( "requireSpec", E.bool True ) ]) measured |> andThen identity
        , Cli.failure ctx dir (check ++ [ "--target=unknown" ]) [ "target" ]
        , Cli.failure ctx dir (check ++ dual ++ dual) [ "target" ]
        , Cli.failure ctx dir ("self-check" :: dual) [ "target" ]
        , source "f b = b\nguard b = requires b (f b)"
        , runJson 1 (save "all") (both False (registration "js") (registration "eco-native"))
        , unchanged "preserve"
        , IO.run 1 (command (check ++ dual))
            |> andThen (\r -> IO.check r.stdout (String.contains "REGISTERED" r.stdout && not (String.contains "PASS" r.stdout)))
        , source (nativeInstances False)
        , IO.write (dir ++ "/Consumer.elm") (S.source "Consumer" "import Proofs\nexamples = [ Proofs.direct 1.0, Proofs.throughCall 1.0, Proofs.nonzero 1.0, Proofs.droppedCall 1.0, Proofs.droppedIf 1.0, Proofs.droppedCmp 1.0, Proofs.droppedEval 1.0, Proofs.droppedSubst 1.0, Proofs.polyConst ]").content
        , IO.compile dir "Consumer.elm" "/dev/null"
        , single 1 (check ++ [ "--target=eco-native" ]) rejectedInstances
        , source (nativeInstances True)
        , IO.compile dir "Proofs.elm" "/dev/null"
        , single 0 (save "eco-native") (expect "eco-native" ("eqWrap" :: instances) [])
        , single 0 replay (expect "eco-native" ("eqWrap" :: instances) [])
        , IO.read path |> andThen (IO.json D.value) |> andThen originalInstances |> andThen (E.encode 0 >> IO.write path)
        , single 1 replay rejectedInstances
        , source exactOverflow
        , IO.compile dir "Proofs.elm" "/dev/null"
        , single 1 (check ++ [ "--target=exact" ])
            (expect "exact"
                [ "cancelLaw", "safeBypass", "boxedGeneral", "boxedSafe", "boxGeneral", "boxSafeLambda", "armedLaw", "unarmedLaw", "twoPhaseSafe", "incSym" ]
                [ "bypass", "bypassBoxed", "boxedOverflow", "badConstRec", "badHelperRec", "bypassDeepId", "bypassCasePrelude2", "boxBypassGlobal", "boxBypassLambda", "twoPhaseBoom", "incBoom", "cancelRecReturn" ]
            )
        , source strict
        , IO.compile dir "Proofs.elm" "/dev/null"
        , single 1 (check ++ [ "--target=js" ]) strictJs
        , single 0 (save "eco-native") accepted
        , runJson 1 (replay ++ dual) (both False strictJs accepted)
        , source portable
        , runJson 0 (save "all") allPass
        , runJson 0 replay allPass
        , single 0 (replay ++ [ "--target=js" ]) (expect "js" stable [])
        , IO.read path |> andThen (IO.json D.value) |> andThen tamper
        , source cancel
        , single 0 (save "exact") (expect "exact" cancellation [])
        , runJson 1 (replay ++ dual) (both False (expect "js" [] cancellation) (expect "eco-native" cancellation []))
        , single 0 (save "eco-native") (expect "eco-native" cancellation [])
        , single 0 replay (expect "eco-native" cancellation [])
        , single 1 (replay ++ [ "--target=js" ]) (expect "js" [] cancellation)
        , source "narrow = claim (equal (2147483648 // 1) -2147483648) refl"
        , single 0 (save "js") (expect "js" [ "narrow" ] [])
        , source cycle3Exact
        , IO.compile dir "Proofs.elm" "/dev/null"
        , single 1 (check ++ [ "--target=exact" ])
            (expect "exact"
                [ "cancelLaw", "c030DagFast" ]
                [ "c024DelaySq", "c024BoxedSq", "c024Countdown", "c027ApplyFn", "c028BigExpr", "c028SmallVal", "c032ResultMap", "c032SortBy", "c032VarHead", "c033DecoyPoison", "c034Abs", "c034Min", "c034WithDefault", "c034RecordUpdate", "c034DivZero" ]
            )
        , source cycle3Js
        , IO.compile dir "Proofs.elm" "/dev/null"
        , single 1 (check ++ [ "--target=js" ])
            (expect "js"
                [ "c039ValidSelfSub" ]
                [ "c026PickBare", "c027ApplyJs", "c032ResultMapJs", "c039WrappedSub", "c039NegSub" ]
            )
        , source cycle3NegZero
        , IO.compile dir "Proofs.elm" "/dev/null"
        , single 1 (check ++ [ "--target=exact" ]) (expect "exact" [ "negZeroInt", "mulNegZeroInt" ] [ "negZeroPoly", "mulNegZeroPoly", "negZeroDirect", "negZeroAdd" ])
        , runJson 1 (check ++ dual)
            (both False
                (expect "js" [ "negZeroInt", "mulNegZeroInt" ] [ "negZeroPoly", "mulNegZeroPoly", "negZeroDirect", "negZeroAdd" ])
                (expect "eco-native" [ "negZeroInt", "mulNegZeroInt" ] [ "negZeroPoly", "mulNegZeroPoly", "negZeroDirect", "negZeroAdd" ])
            )
        , single 0 replay (expect "js" [ "narrow" ] [])
        , single 1 (replay ++ [ "--target=eco-native" ]) (expect "eco-native" [] [ "narrow" ])
        ]
