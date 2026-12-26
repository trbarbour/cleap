-- Prints, for each interface of the pinned Agda, the modules that it imports and the modules whose names its own definitions
-- mention, both by Agda's own account (step CAF9B, doc/reports/REPORT-CAF9B.md). trial.py compares the two. The arguments are
-- the directories of the sources. Standard input has an interface on each line.
--
-- A name knows the module that made it by a number, which is Agda's own hash of that module's name. A number that belongs to
-- none of the given modules is printed as it is.
module Main (main) where

import Control.Monad (forM, forM_)
import Control.Monad.IO.Class (liftIO)
import qualified Data.HashMap.Strict as HashMap
import qualified Data.Map as Map
import qualified Data.Set as Set
import Data.List (intercalate)
import System.Environment (getArgs)
import System.Exit (die)

import Agda.Interaction.Options (defaultOptions, optIncludePaths)
import Agda.Syntax.Abstract.Name (QName, nameId, qnameName)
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
    forM files $ \ file -> decodeFile file >>= liftIO . maybe (die ("no interface of this compiler: " ++ file)) (pure . facts)
  found <- either (const (die "Agda failed while an interface was read")) pure result
  let names = Map.fromList [(n, m) | (m, n, _, _) <- found]
  forM_ found $ \ (m, _, imported, mentioned) -> do
    forM_ imported $ \ i -> say [m, "import", i]
    forM_ (Set.toList mentioned) $ \ n -> say [m, "mention", Map.findWithDefault (show n) n names]
  say ["end", show (length found)]
  where say = putStrLn . intercalate "\t"

facts :: Interface -> (String, String, [String], Set.Set String)
facts i = (prettyShow (iTopLevelModuleName i), show (moduleNameId (iTopLevelModuleName i)), map (prettyShow . fst) (iImportedModules i), Set.map home mentioned)
  where mentioned = namesIn (HashMap.elems (_sigDefinitions (iSignature i))) :: Set.Set QName
        home q = let NameId _ m = nameId (qnameName q) in show m
