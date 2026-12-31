module Course.Highlight exposing (Kind(..), Token, identifiers, tokens)

{-| A small Elm tokenizer, enough to colour code the way an editor does.
Proof vocabulary gets its own colour so the proof language stands out from
the ordinary Elm around it.
-}

import Set exposing (Set)


type Kind
    = Keyword
    | TypeName
    | ProofWord
    | Definition
    | Name
    | Member
    | Number
    | Literal
    | Comment
    | Operator
    | Symbol
    | Space


type alias Token =
    { kind : Kind
    , text : String
    }


tokens : String -> List Token
tokens source =
    scan True (String.toList source) []
        |> List.reverse
        |> qualify


{-| `Expect.equal` is not the proof word `equal`, and `Stack.push` is not a
definition: a name behind a dot belongs to whatever is in front of the dot.
-}
qualify : List Token -> List Token
qualify list =
    case list of
        owner :: dot :: member :: rest ->
            if dot.text == "." && isWord owner && isWord member then
                owner
                    :: dot
                    :: qualify
                        ({ member
                            | kind =
                                if member.kind == TypeName then
                                    TypeName

                                else if member.kind == ProofWord && owner.text == "Proof" then
                                    ProofWord

                                else
                                    Member
                         }
                            :: rest
                        )

            else
                owner :: qualify (dot :: member :: rest)

        _ ->
            list


isWord : Token -> Bool
isWord token =
    List.member token.kind [ ProofWord, Name, Definition, TypeName, Member ]


{-| The identifiers a piece of code mentions, for the vocabulary check. A
name behind a dot is somebody else's, except behind `Proof.`.
-}
identifiers : String -> List String
identifiers source =
    tokens source
        |> List.filter (\token -> List.member token.kind [ ProofWord, Name, Definition, TypeName ])
        |> List.map .text


scan : Bool -> List Char -> List Token -> List Token
scan lineStart chars done =
    case chars of
        [] ->
            done

        '-' :: '-' :: _ ->
            let
                ( comment, rest ) =
                    span (\char -> char /= '\n') chars
            in
            scan False rest (Token Comment (String.fromList comment) :: done)

        '{' :: '-' :: rest ->
            let
                ( comment, after ) =
                    untilClose [ '-', '}' ] rest [ '-', '{' ]
            in
            scan False after (Token Comment comment :: done)

        '"' :: '"' :: '"' :: rest ->
            let
                ( literal, after ) =
                    untilClose [ '"', '"', '"' ] rest [ '"', '"', '"' ]
            in
            scan False after (Token Literal literal :: done)

        '"' :: rest ->
            let
                ( literal, after ) =
                    stringLiteral rest [ '"' ]
            in
            scan False after (Token Literal literal :: done)

        '\'' :: '\\' :: char :: '\'' :: rest ->
            scan False rest (Token Literal (String.fromList [ '\'', '\\', char, '\'' ]) :: done)

        '\'' :: char :: '\'' :: rest ->
            scan False rest (Token Literal (String.fromList [ '\'', char, '\'' ]) :: done)

        char :: rest ->
            if char == '\n' then
                scan True rest (Token Space "\n" :: done)

            else if char == ' ' then
                let
                    ( spaces, after ) =
                        span (\c -> c == ' ') chars
                in
                scan lineStart after (Token Space (String.fromList spaces) :: done)

            else if Char.isDigit char then
                let
                    ( digits, after ) =
                        span (\c -> Char.isAlphaNum c || c == '.') chars
                in
                scan False after (Token Number (String.fromList digits) :: done)

            else if Char.isAlpha char || char == '_' then
                let
                    ( word, after ) =
                        span (\c -> Char.isAlphaNum c || c == '_' || c == '\'') chars

                    text =
                        String.fromList word
                in
                scan False after (Token (classify lineStart text) text :: done)

            else if isOperator char then
                let
                    ( operator, after ) =
                        span isOperator chars
                in
                scan False after (Token Operator (String.fromList operator) :: done)

            else
                scan False rest (Token Symbol (String.fromChar char) :: done)


classify : Bool -> String -> Kind
classify lineStart word =
    if Set.member word keywords then
        Keyword

    else if String.left 1 word |> String.all Char.isUpper then
        TypeName

    else if Set.member word proofWords then
        ProofWord

    else if lineStart then
        Definition

    else
        Name


isOperator : Char -> Bool
isOperator char =
    String.contains (String.fromChar char) "+-*/<>=|&:!^%.\\∀⊢"


keywords : Set String
keywords =
    Set.fromList
        [ "module", "exposing", "import", "as", "type", "alias", "port", "case", "of", "if", "then", "else", "let", "in" ]


proofWords : Set String
proofWords =
    Set.fromList
        [ "claim", "equal", "evaluates", "and", "or", "implies", "forAll", "exists", "when", "assume", "refl", "compute", "rewrite", "rewriteRev", "use", "split", "impossible", "discriminate", "inject", "byCases", "induct", "natInduct", "auto", "omega", "simp", "todo", "trivial", "requires", "terminatesBy" ]


span : (Char -> Bool) -> List Char -> ( List Char, List Char )
span keep chars =
    spanHelp keep chars []


spanHelp : (Char -> Bool) -> List Char -> List Char -> ( List Char, List Char )
spanHelp keep chars taken =
    case chars of
        char :: rest ->
            if keep char then
                spanHelp keep rest (char :: taken)

            else
                ( List.reverse taken, chars )

        [] ->
            ( List.reverse taken, [] )


{-| Everything up to and including the closing marker.
-}
untilClose : List Char -> List Char -> List Char -> ( String, List Char )
untilClose close chars taken =
    if startsWith close chars then
        ( String.fromList (List.reverse taken ++ close), List.drop (List.length close) chars )

    else
        case chars of
            char :: rest ->
                untilClose close rest (char :: taken)

            [] ->
                ( String.fromList (List.reverse taken), [] )


stringLiteral : List Char -> List Char -> ( String, List Char )
stringLiteral chars taken =
    case chars of
        '\\' :: char :: rest ->
            stringLiteral rest (char :: '\\' :: taken)

        '"' :: rest ->
            ( String.fromList (List.reverse ('"' :: taken)), rest )

        '\n' :: _ ->
            ( String.fromList (List.reverse taken), chars )

        char :: rest ->
            stringLiteral rest (char :: taken)

        [] ->
            ( String.fromList (List.reverse taken), [] )


startsWith : List Char -> List Char -> Bool
startsWith prefix chars =
    List.take (List.length prefix) chars == prefix
