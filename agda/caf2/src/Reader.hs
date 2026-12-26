{-# LANGUAGE FlexibleContexts, FlexibleInstances, TypeOperators, UndecidableInstances #-}
-- Prints what Agda itself recorded about modules when it checked them: the options in force, the imports, and what is
-- trusted in each. It is the only program of step CAF2 that uses Agda as a library, so it is built once for each compiler
-- whose interfaces are read. The arguments are the directories
-- of the sources. Standard input has a line `<interface> TAB <source>` for each module; the output is read by
-- Interfaces.hs. It fails if any interface can't be read.
module Main (main) where

import Control.Monad (forM, forM_, unless)
import Control.Monad.IO.Class (liftIO)
import qualified Data.HashMap.Strict as HashMap
import qualified Data.Map as Map
import qualified Data.Set as Set
import qualified Data.Text.Lazy as Text
import Data.Char (isSpace)
import Data.List (intercalate)
import GHC.Generics
import System.Environment (getArgs)
import System.Exit (die)

import Agda.Interaction.Highlighting.Precise (Aspect (..), Aspects (..), toList)
import qualified Agda.Interaction.Highlighting.Range as Range
import Agda.Interaction.Options (PragmaOptions, defaultOptions, optIncludePaths)
import Agda.Syntax.Abstract.Name (QName, nameId, qnameName)
import Agda.Syntax.Builtin (getBuiltinId)
import Agda.Syntax.Common (ModuleNameHash (..), NameId (..))
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Internal.Names (namesIn)
import Agda.Syntax.TopLevelModuleName (moduleNameId)
import Agda.TypeChecking.Monad.Base
import Agda.TypeChecking.Monad.Options (setCommandLineOptions)
import Agda.TypeChecking.Serialise (decodeFile)
import Agda.Utils.FileName (absolute)
import Agda.Utils.Hash (hashString, hashTextFile)
import Agda.Utils.TypeLits (KnownBool)
import Agda.Utils.WithDefault (WithDefault' (..), collapseDefault)
import Agda.Utils.Boolean (Boolean)

import qualified Tokens

main :: IO ()
main = do
  includes <- getArgs
  wanted <- map (break (== '\t')) . lines <$> getContents
  result <- runTCMTop $ do
    setCommandLineOptions defaultOptions { optIncludePaths = includes }   -- where the decoder finds the sources of imports
    forM wanted $ \ (interface, source) -> do
      decoded <- decodeFile interface
      liftIO $ maybe (die ("no interface of this compiler: " ++ interface)) (describe (drop 1 source)) decoded
  found <- either (const (die "Agda failed while an interface was read")) pure result
  -- A name knows the module that made it by a number. One that belongs to none of the modules here is printed as it is.
  -- Agda's two primitive modules are named in any case: it loads them before every other, and nobody has to import them.
  let names = Map.fromList ([(n, m) | (m, n, _) <- found] ++ [(ModuleNameHash (hashString m), m) | m <- ["Agda.Primitive", "Agda.Primitive.Cubical"]])
  forM_ found $ \ (m, own, mentioned) -> forM_ (Set.toList (Set.delete own mentioned)) $ \ n ->
    putStrLn (intercalate "\t" [m, "mention", Map.findWithDefault (show n) n names])
  putStrLn ("end\t" ++ show (length wanted))

-- | The module, its number, and the numbers of the modules whose names its definitions mention.
describe :: FilePath -> Interface -> IO (String, ModuleNameHash, Set.Set ModuleNameHash)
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
  tokens <- maybe (die (source ++ ": the interface has no tokens")) pure (tokensOf i)
  used <- either (die . ((source ++ ": ") ++)) pure (Tokens.uses tokens)
  forM_ (Map.toList (Map.fromListWith min [(u, at) | (at, u) <- used])) $ \ (u, at) -> say "use" [show u, show at]
  let mentioned = Set.map home (namesIn (HashMap.elems (sigDefinitions' (iSignature i))) :: Set.Set QName)
      own = moduleNameId (iTopLevelModuleName i)
  -- Forced here, so that no interface is kept.
  own `seq` Set.size mentioned `seq` pure (prettyShow (iTopLevelModuleName i), own, mentioned)
  where sigDefinitions' = _sigDefinitions
        home q = let NameId _ m = nameId (qnameName q) in m

-- | The tokens that matter to Tokens.hs, each with its line and its text. Nothing if Agda kept no token of a source that has text.
tokensOf :: Interface -> Maybe [(Int, Tokens.Kind, String)]
tokensOf i
  | null marked && Text.any (not . isSpace) (iSource i) = Nothing
  | otherwise = Just (go 1 1 (iSource i) [(r, k) | (r, a) <- marked, Just k <- [kind =<< aspect a]])
  where
    marked = toList (iHighlighting i)
    kind a = case a of
      Number  -> Just Tokens.Number
      String  -> Just Tokens.String
      Keyword -> Just Tokens.Keyword
      Symbol  -> Just Tokens.Symbol
      _       -> Nothing
    -- The place and the line of the text that is left. Places count characters, from 1.
    go _ _ _ [] = []
    go at line rest ((r, k) : more) = line' `seq` (line', k, Text.unpack token) : go (Range.to r) (line' + newlines token) after more
      where (before, here) = Text.splitAt (fromIntegral (Range.from r - at)) rest
            (token, after) = Text.splitAt (fromIntegral (Range.to r - Range.from r)) here
            line' = line + newlines before
    newlines = fromIntegral . Text.count (Text.pack "\n")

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
