module Workshop.Content exposing (Answer, Challenge, Lab, Lesson, Question, Variant, question)

{-| Each skill has one worked example, a guided question, an independent
application and a separate question for mixed practice. The stable slug
is used in links and in progress saved by earlier editions.
-}


type alias Lesson =
    { number : Int
    , slug : String
    , group : String
    , title : String
    , heading : String
    , needs : List Int
    , situation : String
    , need : String
    , walk : String
    , code : String
    , explanation : String
    , rule : String
    , guide : Question
    , solo : Question
    , review : Question
    , labs : List Int
    , challenge : Maybe Int
    , source : Maybe ( String, String )
    }


type alias Answer =
    { text : String, feedback : String }


type alias Question =
    { prompt : String, right : Answer, other : Answer }


question : String -> ( String, String ) -> ( String, String ) -> Question
question prompt ( yes, why ) ( no, hint ) =
    { prompt = prompt, right = Answer yes why, other = Answer no hint }


type alias Challenge =
    { label : String
    , instructions : String
    , header : String
    , code : String
    , solution : String
    , help : String
    , success : String
    }


type alias Variant =
    { label : String, code : String, response : String }


type alias Lab =
    { id : Int
    , name : String
    , header : String
    , modules : List String
    , code : String
    , variant : Maybe Variant
    , instructions : String
    , verified : String
    , challenge : Maybe Challenge
    }
