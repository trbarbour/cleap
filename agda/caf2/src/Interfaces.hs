-- What Reader.hs prints about modules, as a value. Anything unexpected in it is an error.
module Interfaces
  ( Module, borrowed, Facts (..), Mode (..), parseFacts, option, mode, safe, erasure, fatalWarnings, warnsOfIndexedMatch
  ) where

import Data.List (isInfixOf, stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Set as Set
import Data.Set (Set)
import Text.Read (readMaybe)

import Text (splitOn)

type Module = String

data Facts = Facts
  { source     :: FilePath
  , imports    :: Set Module
  , mentions   :: Set Module          -- ^ the other modules whose names its definitions mention
  , options    :: Map String String   -- ^ every option that was in force, by the name of its field in Agda
  , postulates :: [String]
  , compiled   :: [String]            -- ^ definitions with a replacement in the target language
  , foreigns   :: [String]            -- ^ target languages of which the module holds text
  , bindings   :: [(String, String)]  -- ^ what it declares itself of Agda's own: "primitive" or "builtin", and the name
  , warnings   :: [String]
  } deriving (Eq, Show)

data Mode = Plain | Compatible | Erased | Full
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

parseFacts :: String -> Either String (Map Module Facts)
parseFacts text = case reverse (map (splitOn '\t') (lines text)) of
  ["end", n] : body | Just count <- readMaybe n -> do
    facts <- foldr step (Right Map.empty) body
    if Map.size facts == count then Right facts else Left "the reader gave another number of modules than it says"
  _ -> Left "the reader's output has no end"
  where
    -- `body` is reversed, so the lines are taken in their own order.
    step line rest = rest >>= flip add line
    add known [m, "source", s]
      | m `Map.member` known = Left (m ++ " is described twice")
      | otherwise = Right (Map.insert m (Facts s Set.empty Set.empty Map.empty [] [] [] [] []) known)
    add known [m, "import", x]         = change known m $ \ f -> f { imports = Set.insert x (imports f) }
    add known [m, "mention", x]        = change known m $ \ f -> f { mentions = Set.insert x (mentions f) }
    add known [m, "option", name, v]   = change known m $ \ f -> f { options = Map.insert name v (options f) }
    add known [m, "postulate", x]      = change known m $ \ f -> f { postulates = x : postulates f }
    add known [m, "compiled", x]       = change known m $ \ f -> f { compiled = x : compiled f }
    add known [m, "foreign", x]        = change known m $ \ f -> f { foreigns = x : foreigns f }
    add known [m, "binding", k, x]     = change known m $ \ f -> f { bindings = (k, x) : bindings f }
    add known [m, "warning", x]        = change known m $ \ f -> f { warnings = x : warnings f }
    add _ line = Left ("a line of the reader isn't understood: " ++ show line)
    change known m f
      | m `Map.member` known = Right (Map.adjust f m known)
      | otherwise = Left (m ++ " has facts but no source")

-- | What the definitions of a module mention though its imports, given with all that they reach, don't lead there. Agda lets a
-- module use the builtins of whatever was imported before it, so a number may have a type that the module never imports
-- (doc/reports/REPORT-CAF9B.md). Agda loads its two primitive modules before every other.
borrowed :: Set Module -> Facts -> [Module]
borrowed reached f = Set.toList (mentions f `Set.difference` reached `Set.difference` Set.fromList ["Agda.Primitive", "Agda.Primitive.Cubical"])

option :: String -> Facts -> Either String String
option name f = maybe (Left ("this Agda has no option " ++ name)) Right (Map.lookup name (options f))

flag :: String -> Facts -> Either String Bool
flag name f = option name f >>= \ v -> maybe (Left (name ++ " is " ++ v)) Right (readMaybe v)

safe, erasure, fatalWarnings, warnsOfIndexedMatch :: Facts -> Either String Bool
safe = flag "_optSafe"
erasure = flag "_optErasure"
fatalWarnings f = do
  v <- option "_optWarningMode" f
  case ("_warn2Error = True" `isInfixOf` v, "_warn2Error = False" `isInfixOf` v) of
    (True, False) -> Right True
    (False, True) -> Right False
    _             -> Left "the mode for warnings isn't understood"
warnsOfIndexedMatch f = do
  v <- option "_optWarningMode" f
  maybe (Left "the mode for warnings isn't understood") (const (Right ("UnsupportedIndexedMatch_" `isInfixOf` v)))
    (stripPrefix "WarningMode {_warningSet = fromList [" v)

mode :: Facts -> Either String Mode
mode f = do
  cubical <- option "_optCubical" f
  compatible <- flag "_optCubicalCompatible" f
  case (cubical, compatible) of
    ("Just CFull", _)      -> Right Full
    ("Just CErased", _)    -> Right Erased
    ("Nothing", True)      -> Right Compatible
    ("Nothing", False)     -> Right Plain
    (other, _)             -> Left ("unknown Cubical mode " ++ other)
