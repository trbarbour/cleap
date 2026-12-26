-- Prints what an interface of the pinned Agda keeps that can show a builtin which its module uses without importing it (step
-- CAF10, doc/reports/REPORT-CAF10.md). trial.py judges it. The arguments are the directories of the sources. Standard input
-- has an interface on each line. For each module, by Agda's own account:
--
--     import      a module that it imports
--     binds       a builtin that it binds
--     keeps       a definition that is still in the interface. Agda drops private ones that nothing public needs
--     mentions    the module of a name that some kept definition mentions. A name knows its module by Agda's hash of the
--                 module's name, and a hash of none of the given modules is printed as a number
--     writes      a builtin that a token asks for without naming it, with its place in the source, by the audit's own rules
--                 (../../caf2/src/Tokens.hs). Agda keeps the kinds of all tokens, those of dropped definitions too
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
import qualified Agda.Interaction.Highlighting.Range as Range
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

import qualified Tokens

main :: IO ()
main = do
  includes <- getArgs
  files <- lines <$> getContents
  result <- runTCMTop $ do
    setCommandLineOptions defaultOptions { optIncludePaths = includes }
    forM files $ \ file -> decodeFile file >>= liftIO . maybe (die ("no interface of this compiler: " ++ file)) (either die pure . kept)
  found <- either (const (die "Agda failed while an interface was read")) pure result
  let names = Map.fromList [(number, m) | (m, number, _, _) <- found]
  forM_ found $ \ (m, _, mentioned, others) -> do
    forM_ others $ \ (what, value) -> say [m, what, value]
    forM_ (Set.toList mentioned) $ \ n -> say [m, "mentions", Map.findWithDefault (show n) n names]
  say ["end", show (length found)]
  where say = putStrLn . intercalate "\t"

kept :: Interface -> Either String (String, String, Set.Set String, [(String, String)])
kept i = Tokens.uses [(Range.from r, k, text r) | (r, a) <- toList (iHighlighting i), Just k <- [kind =<< aspect a]] >>= \ used -> Right (prettyShow m, show (moduleNameId m), Set.map home (namesIn (HashMap.elems definitions)), concat
  [ [("import", prettyShow n) | (n, _) <- iImportedModules i]
  , [("binds", getBuiltinId b) | b <- Map.keys (iBuiltin i)]
  , [("keeps", d) | d <- sort (map prettyShow (HashMap.keys definitions))]
  , [("writes", show at ++ " " ++ Tokens.builtin u) | (at, u) <- used] ])
  where
    m = iTopLevelModuleName i
    definitions = _sigDefinitions (iSignature i)
    text r = Text.unpack (Text.take (fromIntegral (Range.to r - Range.from r)) (Text.drop (fromIntegral (Range.from r) - 1) (iSource i)))
    kind a = case a of { Number -> Just Tokens.Number; String -> Just Tokens.String; Keyword -> Just Tokens.Keyword; Symbol -> Just Tokens.Symbol; _ -> Nothing }
    home :: QName -> String
    home q = let NameId _ n = nameId (qnameName q) in show n
