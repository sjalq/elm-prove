module Prover.Sites exposing (collect)

{-| Collect protected calls for both contract and termination obligations.
Guards are equality pairs. The kernel supplies the enclosing assumptions.
-}

import Dict exposing (Dict)
import Prover.Elm as Elm exposing (Expr(..), Pattern(..), PrimOp(..))
import Set exposing (Set)


type alias Guard =
    ( Expr, Expr )


type alias Site =
    ( List String, List Guard, List Expr )


type alias Scan =
    { closure : String -> Expr -> Expr, limit : Maybe Int, copies : Dict String (List Site) }


collect : (String -> Expr -> Expr) -> Maybe Int -> String -> Int -> Elm.FuncDecl -> Result String (List Site)
collect closure limit target arity caller =
    scanSites (Scan closure limit Dict.empty) target arity (Set.fromList caller.params) [] [] caller.body


{-| Store guards and extra variables in reverse traversal order. Extending a
path is constant time and only a concrete call materializes the forward lists.
-}
scanSites : Scan -> String -> Int -> Set String -> List String -> List Guard -> Expr -> Result String (List Site)
scanSites scan target arity avoid extraVars conds expr =
    let
        go =
            scanSites scan target arity avoid extraVars conds

        goAll xs =
            List.foldr (\e acc -> Result.map2 (++) (go e) acc) (Ok []) xs

        guarded condition =
            scanSites scan target arity avoid extraVars (condition :: conds)

        bind x more body =
            if Set.member x avoid then
                Err "Duplicate binding in protected call"

            else
                scanSites scan target arity (Set.insert x avoid) (x :: extraVars) (List.foldl (::) conds more) body

        shortCircuit left right expected =
            Result.map2 (++) (go left) (guarded (Tuple.pair left (EBool expected)) right)
    in
    case expr of
        EVar x ->
            let
                place ( vars, guards, actuals ) =
                    ( List.reverse extraVars ++ vars, List.reverse conds ++ guards, actuals )
            in
            -- fallback-ok: Only historical strict argument occurrences repeat sites.
            Ok (List.map place (Dict.get x scan.copies |> Maybe.withDefault []))

        EGlobal name ->
            if name == target then
                Err "Cannot certify an escaping or partially applied protected function"

            else
                Ok []

        ECtor "::" _ ->
            let
                ( items, tail ) =
                    Elm.listSpine expr
            in
            if List.isEmpty items then
                Err "Malformed list in protected call"

            else
                Result.map2 (++) (goAll items) (go tail)

        ECtor _ args ->
            goAll args

        ERecord fields ->
            goAll (List.map Tuple.second fields)

        EAccess r _ ->
            go r

        EUpdate r fields ->
            Result.map2 (++) (go r) (goAll (List.map Tuple.second fields))

        ELam x body ->
            bind x [] body

        ELet x _ rhs body ->
            let
                local =
                    Elm.freshName avoid x
            in
            Result.map2 (++)
                (go (scan.closure x rhs))
                (bind local
                    [ Tuple.pair (EVar local) rhs ]
                    (if local == x then
                        body

                     else
                        Elm.subst x (EVar local) body
                    )
                )

        EIf c t f ->
            Result.map2 (++)
                (go c)
                (Result.map2 (++)
                    (guarded ( c, EBool True ) t)
                    (guarded ( c, EBool False ) f)
                )

        ECase scrut arms ->
            let
                arm ( pat, body ) ( previous, acc ) =
                    let
                        ( matched, vars, next ) =
                            patternToExpr avoid pat

                        facts =
                            List.foldl (::) previous (Tuple.pair scrut matched :: patternFacts pat matched)

                        site =
                            if Set.isEmpty (Set.intersect avoid (Elm.patternVars pat)) then
                                scanSites scan target arity next (List.foldl (::) extraVars vars) facts body

                            else
                                Err "Duplicate pattern variable in protected call"
                    in
                    ( excluded scrut pat :: previous, Result.map2 (\rev calls -> List.foldl (::) rev calls) acc site )
            in
            Result.map2 (++) (go scrut) (Tuple.second (List.foldl arm ( conds, Ok [] ) arms) |> Result.map List.reverse)

        EPrim PAnd [ left, right ] ->
            shortCircuit left right True

        EPrim POr [ left, right ] ->
            shortCircuit left right False

        EPrim _ args ->
            goAll args

        EApp _ _ ->
            let
                ( head, args ) =
                    Elm.unrollApp expr

                -- Scan each strict argument once in the caller. Replay can
                -- reposition its sites without expanding the argument itself.
                relative ( vars, guards, actuals ) =
                    ( List.drop (List.length extraVars) vars, List.drop (List.length conds) guards, actuals )

                immediate fn remaining consumed copies rev =
                    case ( fn, remaining, scan.limit ) of
                        ( ELam x body, a :: rest, _ ) ->
                            case go a of
                                Err reason ->
                                    Err reason

                                Ok calls ->
                                    let
                                        more =
                                            if scan.limit == Nothing then
                                                copies

                                            else
                                                Dict.insert x (List.map relative calls) copies
                                    in
                                    immediate body rest (Dict.insert x a consumed) more (List.foldl (::) rev calls)

                        -- Historical replay also counted each argument of a returned function
                        -- at its original call and at its use in the residual application.
                        ( _, _ :: _, Just _ ) ->
                            let
                                slot =
                                    "$actual" ++ String.fromInt (Dict.size copies)
                            in
                            immediate (ELam slot (EApp fn (EVar slot))) remaining consumed copies rev

                        -- fallback-ok: Arguments of a returned function retain the caller's scope.
                        _ ->
                            let
                                specialize ( vars, guards, actuals ) =
                                    let
                                        env =
                                            List.foldl Dict.remove consumed vars

                                        replace =
                                            Elm.substMany (Dict.toList env)

                                        terms =
                                            List.map replace actuals

                                        facts =
                                            List.map (\( a, b ) -> ( replace a, replace b )) guards

                                        fits =
                                            Elm.withinTermBudget
                                    in
                                    -- Substitution shares replacements. Charge their logical
                                    -- occurrences before any enclosing call can rebuild them.
                                    if List.all fits terms && List.all (\( a, b ) -> fits a && fits b) facts then
                                        Ok ( vars, facts, terms )

                                    else
                                        Err "Protected call exceeds the term budget"

                                combine calls =
                                    if Maybe.map (\limit -> List.length calls + List.length rev > limit) scan.limit == Just True then
                                        Err "Repeated protected calls exceed the certificate inventory"

                                    else
                                        List.foldr (specialize >> Result.map2 (::)) (Ok []) calls
                                            |> Result.map ((++) (List.reverse rev))
                            in
                            -- scale-ok: The fold consumes the remaining arguments once. Only the application tree recurses.
                            scanSites { scan | copies = copies } target arity avoid extraVars conds (List.foldl (\arg f -> EApp f arg) fn remaining)
                                |> Result.andThen combine
            in
            case head of
                EGlobal name ->
                    if name /= target then
                        goAll args

                    else if arity > 0 && List.length args >= arity then
                        goAll args |> Result.map (\nested -> ( List.reverse extraVars, List.reverse conds, List.take arity args ) :: nested)

                    else
                        Err "Cannot certify an escaping or partially applied protected function"

                ELam _ _ ->
                    immediate head args Dict.empty scan.copies []

                -- fallback-ok: A computed head and all its arguments must be inspected.
                _ ->
                    Result.map2 (++) (go head) (goAll args)

        -- fallback-ok: Literal leaves have no calls.
        _ ->
            Ok []


excluded : Expr -> Pattern -> Guard
excluded scrut pat =
    case pat of
        PBool b ->
            Tuple.pair scrut (EBool (not b))

        PAs inner _ ->
            excluded scrut inner

        -- fallback-ok: A nonliteral pattern is excluded by a negative match test.
        _ ->
            Tuple.pair (ECase scrut [ ( pat, EBool True ), ( PWild, EBool False ) ]) (EBool False)


patternFacts : Pattern -> Expr -> List Guard
patternFacts pat matched =
    case ( pat, matched ) of
        ( PAs inner x, _ ) ->
            Tuple.pair (EVar x) matched :: patternFacts inner matched

        ( PRecord fields, _ ) ->
            List.map (\( field, x ) -> Tuple.pair (EVar x) (EAccess matched field)) fields

        ( PCtor _ pats, ECtor _ args ) ->
            List.concat (List.map2 patternFacts pats args)

        -- fallback-ok: A pattern without an alias adds no alias facts.
        _ ->
            []


patternToExpr : Set String -> Pattern -> ( Expr, List String, Set String )
patternToExpr avoid pat =
    case pat of
        PRecord fields ->
            let
                names =
                    List.map Tuple.second fields

                ( whole, wildcards, next ) =
                    patternToExpr (Set.union avoid (Set.fromList names)) PWild
            in
            ( whole, names ++ wildcards, next )

        PWild ->
            let
                w =
                    Elm.freshName avoid "_w"
            in
            ( EVar w, [ w ], Set.insert w avoid )

        PVar x ->
            ( EVar x, [ x ], Set.insert x avoid )

        PInt n ->
            ( EInt n, [], avoid )

        PBool b ->
            ( EBool b, [], avoid )

        PString s ->
            ( EString s, [], avoid )

        PChar c ->
            ( EChar c, [], avoid )

        PUnit ->
            ( EUnit, [], avoid )

        PAs inner x ->
            let
                ( e, vs, av ) =
                    patternToExpr (Set.insert x avoid) inner
            in
            ( e, x :: vs, av )

        PCtor c pats ->
            let
                ( es, vs, av ) =
                    List.foldl
                        (\p ( eAcc, vAcc, avAcc ) ->
                            let
                                ( e1, v1, av1 ) =
                                    patternToExpr avAcc p
                            in
                            ( e1 :: eAcc, List.foldl (::) vAcc v1, av1 )
                        )
                        ( [], [], avoid )
                        pats
            in
            ( ECtor c (List.reverse es), List.reverse vs, av )
