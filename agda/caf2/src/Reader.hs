{-# LANGUAGE FlexibleContexts, FlexibleInstances, TypeOperators, UndecidableInstances #-}
-- Prints what Agda itself recorded about modules when it checked them: the options in force, the imports, and what is
-- trusted in each. It is the only program of step CAF2 that uses Agda as a library, so it is built once for each compiler
-- whose interfaces are read. The arguments are the directories
-- of the sources. Standard input has a line `<interface> TAB <source>` for each module; the output is read by
-- Interfaces.hs. It fails if any interface can't be read.
module Main (main) where

import Control.Monad (forM_, unless)
import Control.Monad.IO.Class (liftIO)
import qualified Data.HashMap.Strict as HashMap
import qualified Data.Map as Map
import qualified Data.Set as Set
import Data.List (intercalate)
import GHC.Generics
import System.Environment (getArgs)
import System.Exit (die)

import Agda.Interaction.Options (PragmaOptions, defaultOptions, optIncludePaths)
import Agda.Syntax.Builtin (getBuiltinId)
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.TypeChecking.Monad.Base
import Agda.TypeChecking.Monad.Options (setCommandLineOptions)
import Agda.TypeChecking.Serialise (decodeFile)
import Agda.Utils.FileName (absolute)
import Agda.Utils.Hash (hashTextFile)
import Agda.Utils.TypeLits (KnownBool)
import Agda.Utils.WithDefault (WithDefault' (..), collapseDefault)
import Agda.Utils.Boolean (Boolean)

main :: IO ()
main = do
  includes <- getArgs
  wanted <- map (break (== '\t')) . lines <$> getContents
  result <- runTCMTop $ do
    setCommandLineOptions defaultOptions { optIncludePaths = includes }   -- where the decoder finds the sources of imports
    forM_ wanted $ \ (interface, source) -> do
      decoded <- decodeFile interface
      liftIO $ maybe (die ("no interface of this compiler: " ++ interface)) (describe (drop 1 source)) decoded
  either (const (die "Agda failed while an interface was read")) pure result
  putStrLn ("end\t" ++ show (length wanted))

describe :: FilePath -> Interface -> IO ()
describe source i = do
  hash <- hashTextFile =<< absolute source
  unless (hash == iSourceHash i) $ die (source ++ " isn't the text that Agda checked")
  let say what values = putStrLn (intercalate "\t" (prettyShow (iTopLevelModuleName i) : what : values))
  say "source" [source]
  forM_ (iImportedModules i) $ \ (m, _) -> say "import" [prettyShow m]
  forM_ (optionFields (iOptionsUsed i)) $ \ (name, setting) -> say "option" [name, setting]
  forM_ (Map.keys (iForeignCode i)) $ \ backend -> say "foreign" [prettyShow backend]
  forM_ (Map.toList (iBuiltin i)) $ \ (name, b) -> say "binding" [case b of { Prim _ -> "primitive"; _ -> "builtin" }, getBuiltinId name]
  forM_ (Set.toList (iWarnings i)) $ \ w -> say "warning" [show (warningName (tcWarning w))]
  forM_ (HashMap.toList (sigDefinitions' (iSignature i))) $ \ (name, d) -> do
    case theDef d of
      Axiom {} -> say "postulate" [prettyShow name]
      _        -> pure ()
    unless (Map.null (defCompiledRep d)) $ say "compiled" [prettyShow name]
  where sigDefinitions' = _sigDefinitions

-- Every field of the options with its value. A default counts as the value that it stands for.
optionFields :: PragmaOptions -> [(String, String)]
optionFields = fields . from

class OptionFields f where fields :: f p -> [(String, String)]
instance OptionFields f => OptionFields (M1 D c f) where fields (M1 x) = fields x
instance OptionFields f => OptionFields (M1 C c f) where fields (M1 x) = fields x
instance (OptionFields f, OptionFields g) => OptionFields (f :*: g) where fields (x :*: y) = fields x ++ fields y
instance (Selector s, Value a) => OptionFields (M1 S s (K1 R a)) where fields m@(M1 (K1 x)) = [(selName m, value x)]

class Value a where value :: a -> String
instance {-# OVERLAPPABLE #-} Show a => Value a where value = show
instance {-# OVERLAPPING #-} (Show a, Boolean a, KnownBool b) => Value (WithDefault' a b) where value = show . collapseDefault
