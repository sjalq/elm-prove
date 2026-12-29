module Compatibility exposing (cases)

import IO exposing (Context, Task(..), andThen)
import Json.Decode as D
import Json.Encode as E
import JsonEdit as J exposing (Key(..))
import Scenario as S exposing (proof, source)


cases : Context -> List ( String, Task () )
cases ctx =
    [ ( "Legacy composition, immediate contract and recursive let certificates", IO.each (legacy ctx) exports )
    , ( "An integer countdown requires explicit Int and never narrows polymorphic callers"
      , IO.all
            [ S.roundTrip ctx
                [ proof """step : Int -> Bool
step n = n <= 0 || step (n - 1)
forward n = step n
again n = forward n
termination n = terminatesBy (step n) n
ends n = claim (equal (again n) (step n)) refl
""" ]
                |> andThen
                    (\rows ->
                        IO.check "Expected checked Int measure and theorem" (List.map .name rows == [ "termination", "ends" ] && List.all (\r -> S.verified r && String.contains "Int" r.goal) rows)
                    )
            , S.check ctx
                [ proof """spin n = if n <= 0 then 0 else if n < 1 then spin n else spin (n - 1)
idNum n = n + 0
badSpin n = terminatesBy (spin n) n
badId n = terminatesBy (idNum n) n
badLaw n = claim (equal (idNum n) n) omega
""" ]
                |> andThen (S.expectRows [] [ "badSpin", "badId", "badLaw" ])
            ]
      )
    , ( "Legacy duplicate calls need the exact inventory and two valid proofs", strictInventory ctx )
    , ( "Old Int arithmetic laws cannot certify inferred number"
      , IO.all
            [ IO.json S.bundleDecoder cancellation
                |> andThen (S.replay ctx)
                |> andThen
                    (\r ->
                        S.expectRows [] [ "cancel" ] r
                            |> andThen (\_ -> IO.check (S.details r) (String.contains "Check.accept rejected" (S.details r)))
                    )
            , IO.json S.bundleDecoder additiveZero
                |> andThen (S.replay ctx)
                |> andThen
                    (\r ->
                        S.expectRows [] [ "zero" ] r
                            |> andThen (\_ -> IO.check (S.details r) (String.contains "Check.accept rejected" (S.details r)))
                    )
            ]
      )
    , ( "Legacy Int binders migrate through negation, existential bodies and list induction", migratedBinders ctx )
    , ( "Source coordinates cannot change a generated composition binder"
      , S.roundTrip ctx [ proof """p b =
    case b of
        True -> claim (equal ((identity >> identity) 1) 1) refl
        False -> claim (equal ((identity >> identity) 1) 1) refl
""" ] |> IO.map (always ())
      )
    , ( "Initialization precedes proof erasure on both paths", initialization ctx )
    , ( "A returned function receives strict arguments from the caller's scope", overapplication ctx )
    , ( "An alias of a lifted recursive function creates no second closure", liftedAlias ctx )
    , ( "Mutual inference never grants totality", mutual ctx )
    ]


legacy : Context -> ( String, String, String ) -> Task ()
legacy ctx ( original, before, after ) =
    let
        replay data =
            let
                changed =
                    List.map (\f -> { f | content = String.replace before after f.content }) data.files

                name =
                    String.join ", " (List.map .name data.certificates)
            in
            IO.label name
                (IO.all
                    [ S.replay ctx data |> andThen (\r -> IO.check (S.details r) (r.ok && List.map S.fullName r.results == List.map .name data.certificates && List.all S.verified r.results))
                    , S.roundTrip ctx data.files |> IO.map (always ())
                    , IO.check "No source change was made" (changed /= data.files)
                    , S.replay ctx { data | files = changed }
                        |> andThen (\r -> IO.check "Accepted a changed goal" (not r.ok && List.isEmpty r.errors && List.any (.message >> String.contains "differs from source obligation") r.results))
                    ]
                )
    in
    IO.json S.bundleDecoder original |> andThen replay


strictInventory : Context -> Task ()
strictInventory ctx =
    let
        test data =
            case data.certificates of
                [ first, second ] ->
                    let
                        replay entries =
                            S.replay ctx { data | certificates = entries }
                    in
                    IO.all
                        [ S.roundTrip ctx data.files |> andThen (\rows -> IO.check "Repeated strict argument during generation" (List.map S.fullName rows == [ first.name ]))
                        , replay [ first, second, { second | name = "Strict.guard @ Strict.caller#3" } ]
                            |> andThen (\r -> IO.check (S.details r) (not r.ok && List.member "Certificate names do not cover the source obligations exactly" r.errors))
                        , J.replace [ Field "nodes", Index 0, Field "e", Field "b" ] (E.bool False) second.certificate
                            |> andThen (\bad -> replay [ first, { second | certificate = bad } ])
                            |> andThen (S.expectRows [ "guard @ Strict.caller#1" ] [ "guard @ Strict.caller#2" ])
                        ]

                _ ->
                    Failed "Expected the original pair of strict argument certificates"
    in
    IO.json S.bundleDecoder strictExport |> andThen test


initialization : Context -> Task ()
initialization ctx =
    let
        files =
            [ proof "p = claim Proof.true (use p)" ]

        rejected result =
            IO.all
                [ S.expectRows [] [ "p" ] result
                , IO.check "Expected an eager cycle" (String.contains "cyclic value initialization" (S.details result))
                ]
    in
    S.roundTrip ctx [ proof "p = claim Proof.true refl" ]
        |> andThen
            (\rows ->
                IO.all
                    [ S.check ctx files |> andThen rejected
                    , S.replay ctx (S.bundle files rows) |> andThen rejected
                    ]
            )


overapplication : Context -> Task ()
overapplication ctx =
    let
        caller value =
            [ proof ("need b = b\ncaller = (\\x -> identity) True ((\\x -> x) (need " ++ value ++ "))\nguard b = requires b (need b)") ]

        name =
            "guard @ Proofs.caller#1"
    in
    IO.all
        [ S.roundTrip ctx (caller "True") |> andThen (\rows -> IO.check "Expected one protected call" (List.map .name rows == [ name ]))
        , S.check ctx (caller "False")
            |> andThen
                (\r ->
                    IO.all
                        [ S.expectRows [] [ name ] r
                        , S.find name r.results |> andThen (\row -> IO.check row.message (String.contains "False == True" row.goal))
                        ]
                )
        ]


liftedAlias : Context -> Task ()
liftedAlias ctx =
    let
        files value =
            [ proof (String.replace "$value" value """need b = b
guard b = requires b (need b)
caller =
    let
        step_loop b =
            let
                step = step_loop
            in
            if b then need $value else step True
    in
    step_loop False""") ]

        name =
            "guard @ Proofs.caller#1"
    in
    IO.all
        [ S.roundTrip ctx (files "True") |> andThen (\rows -> IO.check "Expected exactly one guarded call" (List.map .name rows == [ name ] && List.all S.verified rows))
        , S.check ctx (files "False") |> andThen (S.expectRows [] [ name ])
        ]


mutual : Context -> Task ()
mutual ctx =
    let
        files =
            [ source "Cycle" "f x = g x\ng x = f x", proof "ok = trivial" ]

        inspect r =
            IO.all
                [ S.expectRows [ "ok" ] [] r
                , IO.check "Mutual calls admitted without termination evidence" (List.all (\n -> List.member n r.nonTotalFunctions) [ "Cycle.f", "Cycle.g" ])
                ]
    in
    IO.all
        [ S.check ctx files |> andThen inspect
        , S.roundTrip ctx files |> IO.map (always ())
        , S.expectSourceError ctx [ "type mismatch" ] [ source "Cycle" "f x = g x\ng y = if y then f 0 else 0", proof "ok = trivial" ]
        ]


migratedBinders : Context -> Task ()
migratedBinders ctx =
    let
        demote entry =
            let
                intSort =
                    E.object [ ( "name", E.string "Int" ), ( "args", E.list identity [] ) ]

                change path _ keys acc =
                    if List.member "require" keys then
                        acc
                            |> andThen
                                (J.edit path
                                    (\v ->
                                        if D.decodeValue (D.field "require" D.string) v == Ok "number" then
                                            Done intSort

                                        else
                                            Done v
                                    )
                                )

                    else
                        acc
            in
            J.objects change entry.certificate (Done entry.certificate)
                |> IO.map (S.Entry entry.name)

        files =
            [ proof """incAll xs =
    case xs of
        [] -> []
        h :: t -> (h + 1) :: incAll t

inducted xs =
    case xs of
        [] -> claim (equal (List.length (incAll [])) (List.length [])) refl
        h :: t -> claim (equal (List.length (incAll (h :: t))) (List.length (h :: t))) (rewrite (inducted t) refl)

negated = claim (Proof.not (Proof.and (Proof.forAll (\\x -> equal (x + 0) (x + 0))) (equal True False))) auto

nestedExists = claim (Proof.exists (\\x -> Proof.forAll (\\y -> equal (x + y) (y + x)))) auto
"""
            ]

        boolChain depth entry =
            let
                prepend nodes =
                    let
                        base =
                            List.length nodes

                        step k =
                            E.object
                                [ ( "tag", E.string "NBoolCases" )
                                , ( "e", E.object [ ( "tag", E.string "EBool" ), ( "b", E.bool True ) ] )
                                , ( "i", E.int (base - 1 + k) )
                                , ( "j", E.int (base - 1 + k) )
                                ]
                    in
                    E.list identity (nodes ++ List.map step (List.range 0 (depth - 1)))
            in
            J.edit [ Field "nodes" ] (IO.decode (D.list D.value) >> IO.map prepend) entry.certificate
                |> IO.map (S.Entry entry.name)

        replay rows =
            let
                data =
                    S.bundle files rows

                dagFiles =
                    [ proof "p n = claim (equal (n + 0) (n + 0)) refl" ]
            in
            IO.all
                [ IO.collect demote data.certificates
                    |> andThen (\entries -> S.replay ctx { data | certificates = entries })
                    |> andThen (S.expectRows [ "inducted", "negated", "nestedExists" ] [])
                , S.roundTrip ctx dagFiles
                    |> andThen
                        (\pRows ->
                            case (S.bundle dagFiles pRows).certificates of
                                [ entry ] ->
                                    demote entry
                                        |> andThen (boolChain 32)
                                        |> andThen (\chained -> S.replay ctx { files = dagFiles, certificates = [ chained ] })
                                        |> andThen (S.expectRows [ "p" ] [])

                                _ ->
                                    Failed "Expected one certificate for NBoolCases DAG"
                        )
                ]
    in
    S.roundTrip ctx files |> andThen replay


{-| Real standalone exports from 6c820507. These inputs must not be
regenerated by the checker under test.
-}
cancellation : String
cancellation =
    "{\"files\":[{\"path\":\"Cancel.elm\",\"content\":\"module Cancel exposing (..)\\nimport Proof exposing (..)\\ncancel n = claim (equal ((n + 2) - 2) n) omega\\n\"}],\"certificates\":[{\"name\":\"Cancel.cancel\",\"certificate\":{\"goal\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PSub\",\"args\":[{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":2}]},{\"tag\":\"EInt\",\"n\":2}]},\"b\":{\"tag\":\"EVar\",\"x\":\"n\"}}},\"nodes\":[{\"tag\":\"NCompute\",\"fl\":0,\"fr\":0,\"l\":{\"tag\":\"EPrim\",\"op\":\"PSub\",\"args\":[{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":2}]},{\"tag\":\"EInt\",\"n\":2}]},\"r\":{\"tag\":\"EPrim\",\"op\":\"PSub\",\"args\":[{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":2}]},{\"tag\":\"EInt\",\"n\":2}]}},{\"tag\":\"NCompute\",\"fl\":0,\"fr\":0,\"l\":{\"tag\":\"EVar\",\"x\":\"n\"},\"r\":{\"tag\":\"EVar\",\"x\":\"n\"}},{\"tag\":\"NIntAxiom\",\"ax\":{\"tag\":\"AxAddSub\",\"x\":{\"tag\":\"EVar\",\"x\":\"n\"},\"y\":{\"tag\":\"EInt\",\"n\":2}}},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EVar\",\"x\":\"n\"}},{\"tag\":\"NTrans\",\"i\":2,\"j\":3},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EVar\",\"x\":\"n\"}},{\"tag\":\"NTrans\",\"i\":0,\"j\":4},{\"tag\":\"NTrans\",\"i\":1,\"j\":5},{\"tag\":\"NSym\",\"i\":7},{\"tag\":\"NTrans\",\"i\":6,\"j\":8},{\"tag\":\"NForAllIntro\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"i\":9}]}}]}"


additiveZero : String
additiveZero =
    "{\"files\":[{\"path\":\"Zero.elm\",\"content\":\"module Zero exposing (..)\\nimport Proof exposing (..)\\nzero n = claim (equal (n + 0) n) omega\\n\"}],\"certificates\":[{\"name\":\"Zero.zero\",\"certificate\":{\"goal\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EVar\",\"x\":\"n\"}}},\"nodes\":[{\"tag\":\"NCompute\",\"fl\":0,\"fr\":0,\"l\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"r\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}},{\"tag\":\"NCompute\",\"fl\":0,\"fr\":0,\"l\":{\"tag\":\"EVar\",\"x\":\"n\"},\"r\":{\"tag\":\"EVar\",\"x\":\"n\"}},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EVar\",\"x\":\"n\"}},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EInt\",\"n\":0}},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}},{\"tag\":\"NSubst\",\"v\":\"$a\",\"t\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"$a\"},{\"tag\":\"EInt\",\"n\":0}]}},\"i\":2,\"j\":4},{\"tag\":\"NSubst\",\"v\":\"$b\",\"t\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EVar\",\"x\":\"$b\"}]}},\"i\":3,\"j\":5},{\"tag\":\"NIntAxiom\",\"ax\":{\"tag\":\"AxAddZeroRight\",\"x\":{\"tag\":\"EVar\",\"x\":\"n\"}}},{\"tag\":\"NTrans\",\"i\":6,\"j\":7},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EVar\",\"x\":\"n\"}},{\"tag\":\"NTrans\",\"i\":0,\"j\":8},{\"tag\":\"NTrans\",\"i\":1,\"j\":9},{\"tag\":\"NSym\",\"i\":11},{\"tag\":\"NTrans\",\"i\":10,\"j\":12},{\"tag\":\"NForAllIntro\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"i\":13}]}}]}"


strictExport : String
strictExport =
    "{\"files\":[{\"path\":\"Strict.elm\",\"content\":\"module Strict exposing (..)\\nimport Proof exposing (..)\\nneed b = b\\nguard b = requires b (need b)\\ncaller = (\\\\x -> x) (need True)\\n\"}],\"certificates\":[{\"name\":\"Strict.guard @ Strict.caller#1\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}},{\"name\":\"Strict.guard @ Strict.caller#2\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}}]}"


exports : List ( String, String, String )
exports =
    [ ( "{\"files\":[{\"path\":\"Branches.elm\",\"content\":\"module Branches exposing (..)\\nimport Proof exposing (claim, equal, refl, assume)\\nl = claim (Proof.or Proof.true (Proof.forAll (\\\\n -> equal (n + 0) (n + 0)))) (Proof.left refl)\\nr = claim (Proof.or (Proof.forAll (\\\\n -> equal (n + 0) (n + 0))) Proof.true) (Proof.right refl)\\na = assume (Proof.forAll (\\\\n -> equal (n + 0) (n + 0))) (claim Proof.true refl)\\n\\n\"}],\"certificates\":[{\"name\":\"Branches.l\",\"certificate\":{\"goal\":{\"tag\":\"FOr\",\"p\":{\"tag\":\"FTrue\"},\"q\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}}},\"nodes\":[{\"tag\":\"NTrueIntro\"},{\"tag\":\"NOrLeft\",\"q\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}},\"i\":0}]}},{\"name\":\"Branches.r\",\"certificate\":{\"goal\":{\"tag\":\"FOr\",\"p\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}},\"q\":{\"tag\":\"FTrue\"}},\"nodes\":[{\"tag\":\"NTrueIntro\"},{\"tag\":\"NOrRight\",\"p\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}},\"i\":0}]}},{\"name\":\"Branches.a\",\"certificate\":{\"goal\":{\"tag\":\"FImplies\",\"p\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}},\"q\":{\"tag\":\"FTrue\"}},\"nodes\":[{\"tag\":\"NAssume\",\"p\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}}},{\"tag\":\"NTrueIntro\"},{\"tag\":\"NDischarge\",\"p\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}},\"i\":1}]}}]}", "n + 0", "n + 1" )
    , ( "{\"files\":[{\"path\":\"Nested.elm\",\"content\":\"module Nested exposing (..)\\nimport Proof exposing (..)\\npair = claim (Proof.and Proof.true (Proof.forAll (\\\\n -> equal (n + 0) (n + 0)))) (Proof.split refl refl)\\n\"}],\"certificates\":[{\"name\":\"Nested.pair\",\"certificate\":{\"goal\":{\"tag\":\"FAnd\",\"p\":{\"tag\":\"FTrue\"},\"q\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]},\"b\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}}}},\"nodes\":[{\"tag\":\"NTrueIntro\"},{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EPrim\",\"op\":\"PAdd\",\"args\":[{\"tag\":\"EVar\",\"x\":\"n\"},{\"tag\":\"EInt\",\"n\":0}]}},{\"tag\":\"NForAllIntro\",\"x\":{\"name\":\"n\",\"sort\":{\"name\":\"Int\",\"args\":[]}},\"i\":1},{\"tag\":\"NAndIntro\",\"i\":0,\"j\":2}]}}]}", "n + 0", "n + 1" )
    , ( strictExport, "need True", "need False" )
    , ( "{\"files\":[{\"path\":\"Returned.elm\",\"content\":\"module Returned exposing (..)\\nimport Proof exposing (..)\\nneed b = b\\nguard b = requires b (need b)\\ncaller = (\\\\x -> identity) True ((\\\\x -> x) (need True))\\n\"}],\"certificates\":[{\"name\":\"Returned.guard @ Returned.caller#1\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}},{\"name\":\"Returned.guard @ Returned.caller#2\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}},{\"name\":\"Returned.guard @ Returned.caller#3\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}},{\"name\":\"Returned.guard @ Returned.caller#4\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}}]}", "need True", "need False" )
    , ( "{\"files\":[{\"path\":\"C025.elm\",\"content\":\"module C025 exposing (..)\\nimport Proof exposing (..)\\np = claim (equal ((identity >> identity) 1) 1) refl\\n\"}],\"certificates\":[{\"name\":\"C025.p\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"ELet\",\"x\":\"$l\",\"signature\":null,\"rhs\":{\"tag\":\"EGlobal\",\"x\":\"Basics.identity\"},\"b\":{\"tag\":\"ELet\",\"x\":\"$r\",\"signature\":null,\"rhs\":{\"tag\":\"EGlobal\",\"x\":\"Basics.identity\"},\"b\":{\"tag\":\"ELam\",\"x\":\"$x\",\"b\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"EVar\",\"x\":\"$r\"},\"a\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"EVar\",\"x\":\"$l\"},\"a\":{\"tag\":\"EVar\",\"x\":\"$x\"}}}}}},\"a\":{\"tag\":\"EInt\",\"n\":1}},\"b\":{\"tag\":\"EInt\",\"n\":1}},\"nodes\":[{\"tag\":\"NCompute\",\"fl\":5,\"fr\":0,\"l\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"ELet\",\"x\":\"$l\",\"signature\":null,\"rhs\":{\"tag\":\"EGlobal\",\"x\":\"Basics.identity\"},\"b\":{\"tag\":\"ELet\",\"x\":\"$r\",\"signature\":null,\"rhs\":{\"tag\":\"EGlobal\",\"x\":\"Basics.identity\"},\"b\":{\"tag\":\"ELam\",\"x\":\"$x\",\"b\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"EVar\",\"x\":\"$r\"},\"a\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"EVar\",\"x\":\"$l\"},\"a\":{\"tag\":\"EVar\",\"x\":\"$x\"}}}}}},\"a\":{\"tag\":\"EInt\",\"n\":1}},\"r\":{\"tag\":\"EInt\",\"n\":1}}]}}]}", ") 1) 1)", ") 1) 2)" )
    , ( "{\"files\":[{\"path\":\"C048.elm\",\"content\":\"module C048 exposing (..)\\nimport Proof exposing (..)\\nneed b = b\\ndirect = (\\\\x -> need x) True\\nguard b = requires b (need b)\\n\"}],\"certificates\":[{\"name\":\"C048.guard @ C048.direct#1\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EBool\",\"b\":true},\"b\":{\"tag\":\"EBool\",\"b\":true}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EBool\",\"b\":true}}]}}]}", "need x) True", "need x) False" )
    , ( "{\"files\":[{\"path\":\"C049.elm\",\"content\":\"module C049 exposing (..)\\nimport Proof exposing (..)\\ninside =\\n    claim\\n        (equal\\n            (let\\n                go ys =\\n                    case ys of\\n                        [] -> 2\\n                        _ :: rest -> go rest\\n             in\\n             go []\\n            ) 2)\\n        refl\\n\"}],\"certificates\":[{\"name\":\"C049.inside\",\"certificate\":{\"goal\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"ELet\",\"x\":\"go\",\"signature\":null,\"rhs\":{\"tag\":\"EGlobal\",\"x\":\"C049.inside.$let_go_7_17\"},\"b\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"EVar\",\"x\":\"go\"},\"a\":{\"tag\":\"ECtor\",\"c\":\"[]\",\"args\":[]}}},\"b\":{\"tag\":\"EInt\",\"n\":2}},\"nodes\":[{\"tag\":\"NCompute\",\"fl\":3,\"fr\":0,\"l\":{\"tag\":\"ELet\",\"x\":\"go\",\"signature\":null,\"rhs\":{\"tag\":\"EGlobal\",\"x\":\"C049.inside.$let_go_7_17\"},\"b\":{\"tag\":\"EApp\",\"f\":{\"tag\":\"EVar\",\"x\":\"go\"},\"a\":{\"tag\":\"ECtor\",\"c\":\"[]\",\"args\":[]}}},\"r\":{\"tag\":\"EInt\",\"n\":2}}]}}]}", ") 2)", ") 3)" )
    , ( "{\"files\":[{\"path\":\"Rows.elm\",\"content\":\"module Rows exposing (..)\\nimport Proof exposing (..)\\np r = claim (equal r.x r.x) refl\\n\"}],\"certificates\":[{\"name\":\"Rows.p\",\"certificate\":{\"goal\":{\"tag\":\"FForAll\",\"x\":{\"name\":\"r\",\"sort\":{\"row\":\"?8\",\"fields\":[{\"k\":\"x\",\"sort\":{\"var\":\"?7:a\"}}]}},\"p\":{\"tag\":\"FEq\",\"a\":{\"tag\":\"EAccess\",\"r\":{\"tag\":\"EVar\",\"x\":\"r\"},\"f\":\"x\"},\"b\":{\"tag\":\"EAccess\",\"r\":{\"tag\":\"EVar\",\"x\":\"r\"},\"f\":\"x\"}}},\"nodes\":[{\"tag\":\"NRefl\",\"e\":{\"tag\":\"EAccess\",\"r\":{\"tag\":\"EVar\",\"x\":\"r\"},\"f\":\"x\"}},{\"tag\":\"NForAllIntro\",\"x\":{\"name\":\"r\",\"sort\":{\"row\":\"?8\",\"fields\":[{\"k\":\"x\",\"sort\":{\"var\":\"?7:a\"}}]}},\"i\":0}]}}]}", "r.x r.x", "r.x r.y" )
    ]
