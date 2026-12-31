module Course.Types exposing (Model, Msg(..), Reply, Route(..), Theme(..))

import Course.Engine as Engine
import Course.Figure as Figure
import Course.Lab as Lab
import Course.Skill exposing (SkillId)
import Dict exposing (Dict)
import Set exposing (Set)


type Route
    = Home
    | Lesson SkillId
    | Gallery


type Theme
    = Light
    | Dark


{-| A learner's answer to one question: the options ticked, and whether they
asked for it to be marked.
-}
type alias Reply =
    { picked : Set Int
    , marked : Bool
    }


type alias Model =
    { route : Route
    , mastered : Set String
    , labs : Dict String Lab.State
    , answers : Dict ( String, Int ) Reply
    , theme : Theme
    , hover : Maybe SkillId
    , width : Int
    , fresh : List SkillId
    , frames : Dict String Figure.Step
    }


type Msg
    = HashChanged String
    | Hovered (Maybe SkillId)
    | Edited String String
    | LeftEditor String
    | Requested String
    | Computed String
    | Prepared String
    | Reset String
    | Revealed String
    | Hinted String
    | PickedTab String Int
    | PickedTarget String Engine.Target
    | ToggledHeader String
    | AskedSteps String String
    | HidSteps String
    | ToggledSteps String
    | Attacked String Engine.Attack
    | Chose String Int Int
    | Marked String Int
    | Stepped String Int
    | Sought String
    | Skipped SkillId
    | ToggledTheme
    | Forgot
    | Resized Int
    | Ignored
