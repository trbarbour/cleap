-- Prints what an interface of the pinned Agda keeps that can show a builtin which its module uses without importing it (step
-- CAF10, doc/reports/REPORT-CAF10.md). trial.py judges it. The arguments are the directories of the sources. Standard input
-- has an interface on each line. For each module, by Agda's own account:
--
--     import      a module that it imports
--     binds       a builtin that it binds
--     keeps       a definition that is still in the interface. Agda drops private ones that nothing public needs
--     mentions    the module of a name that some kept definition mentions. A name knows its module by Agda's hash of the
--                 module's name, and a hash of none of the given modules is printed as a number
--     writes      a token that asks for a builtin without naming it, with its place in the source: a number, a text, a
--                 character, `quote`, `quoteTerm`, or the `in` of `with … in …`. Agda keeps the kinds of all tokens, those
--                 of dropped definitions too
module Main (main) where

import Control.Monad (forM, forM_)
import Control.Monad.IO.Class (liftIO)
import qualified Data.HashMap.Strict as HashMap
import qualified Data.Map as Map
import qualified Data.Set as Set
import qualified Data.Text.Lazy as Text
import Data.List (intercalate, sort)
import System.Environment (getArgs)
import System.Exit (die)

import Agda.Interaction.Highlighting.Precise (Aspect (..), Aspects (..), toList)
import Agda.Interaction.Highlighting.Range (Range (..))
import Agda.Interaction.Options (defaultOptions, optIncludePaths)
import Agda.Syntax.Abstract.Name (QName, nameId, qnameName)
import Agda.Syntax.Builtin (getBuiltinId)
import Agda.Syntax.Common (NameId (..))
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Internal.Names (namesIn)
import Agda.Syntax.TopLevelModuleName (moduleNameId)
import Agda.TypeChecking.Monad.Base
import Agda.TypeChecking.Monad.Options (setCommandLineOptions)
import Agda.TypeChecking.Serialise (decodeFile)

main :: IO ()
main = do
  includes <- getArgs
  files <- lines <$> getContents
  result <- runTCMTop $ do
    setCommandLineOptions defaultOptions { optIncludePaths = includes }
    forM files $ \ file -> decodeFile file >>= liftIO . maybe (die ("no interface of this compiler: " ++ file)) (pure . kept)
  found <- either (const (die "Agda failed while an interface was read")) pure result
  let names = Map.fromList [(number, m) | (m, number, _, _) <- found]
  forM_ found $ \ (m, _, mentioned, others) -> do
    forM_ others $ \ (what, value) -> say [m, what, value]
    forM_ (Set.toList mentioned) $ \ n -> say [m, "mentions", Map.findWithDefault (show n) n names]
  say ["end", show (length found)]
  where say = putStrLn . intercalate "\t"

kept :: Interface -> (String, String, Set.Set String, [(String, String)])
kept i = (prettyShow m, show (moduleNameId m), Set.map home (namesIn (HashMap.elems definitions)), concat
  [ [("import", prettyShow n) | (n, _) <- iImportedModules i]
  , [("binds", getBuiltinId b) | b <- Map.keys (iBuiltin i)]
  , [("keeps", d) | d <- sort (map prettyShow (HashMap.keys definitions))]
  , [("writes", show at ++ " " ++ b) | (at, b) <- asks [] [(from r, aspect a, text r) | (r, a) <- toList (iHighlighting i)]] ])
  where
    m = iTopLevelModuleName i
    definitions = _sigDefinitions (iSignature i)
    text r = Text.unpack (Text.take (fromIntegral (to r - from r)) (Text.drop (fromIntegral (from r) - 1) (iSource i)))
    home :: QName -> String
    home q = let NameId _ n = nameId (qnameName q) in show n

-- | The builtins that the tokens ask for. The first argument has the keywords `let` and `with` that are still open, the last
-- one first: an `in` belongs to it, and after `with` it asks for the equality. A `let` in a `do` has no `in` and stays open. At
-- worst that hides an `in` of a `with` around it.
asks :: [String] -> [(Int, Maybe Aspect, String)] -> [(Int, String)]
asks _ [] = []
asks open ((at, kind, text) : rest) = case (kind, text) of
  (Just Number, _) | any (`elem` ".eE") text, take 2 text `notElem` ["0x", "0X"] -> found "FLOAT"
                   | otherwise -> found "NATURAL"
  (Just String, '\'' : _)     -> found "CHAR"
  (Just String, _)            -> found "STRING"
  (Just Keyword, "quote")     -> found "QNAME"
  (Just Keyword, "quoteTerm") -> found "AGDATERM"
  (Just Keyword, "in") | "let" : outer <- open  -> asks outer rest
                       | "with" : _    <- open  -> found "EQUALITY"
  (Just Keyword, _) | text `elem` ["let", "with"] -> asks (text : open) rest
  _                           -> asks open rest
  where found b = (at, b) : asks open rest
