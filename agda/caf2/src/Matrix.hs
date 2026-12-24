{-# LANGUAGE LambdaCase #-}
-- Produces the evidence: each case under each policy in a directory of its own, so that no interface made under one policy
-- is there for another. The fixtures are CAF1's, unchanged, and the claims beside this directory.
module Matrix (matrix) where

import Control.Monad (forM_)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.List (sort)
import Data.Maybe (fromJust)
import System.Directory
import System.FilePath

import Evidence
import Interfaces
import Run
import Text (replaceAll, trim)

-- | matrix <directory of step CAF2> <scratch directory> <directory of the compilers> <their names>
matrix :: FilePath -> FilePath -> FilePath -> [String] -> IO String
matrix here scratch compilers names = do
  records <- parallel [oneCase here scratch (compilers </> n) n p c | n <- names, p <- every, c <- cases]
  pure (showLog names (concat records))

oneCase :: FilePath -> FilePath -> FilePath -> String -> Policy -> Case -> IO [Record]
oneCase here scratch tools name p c = do
  let dir = scratch </> intercalateDash [name, show p, caseName c]
      home = dir </> "home"
      agda = tools </> "agda"
  createDirectory dir >> createDirectory home
  forM_ [here </> "../caf1/probes", here </> "../caf1/programs", here </> "claims"] $ \ d -> agdaFiles d >>= mapM_ (copyInto dir)
  settings <- case p of
    Strict     -> [] <$ writeFile (dir </> "caf2.agda-lib") "name: caf2\ninclude: .\nflags: -W error\n"
    Diagnostic -> pure ["--no-libraries", "-W", "noUnsupportedIndexedMatch", "-i", "."]
  dataDir <- trim . output <$> run dir home agda ["--print-agda-data-dir"] ""
  let builtins = dataDir </> "lib/prim"
      check m = run dir home agda (settings ++ [m ++ ".agda"]) ""
      try = \case
        Source  -> check (sourceModule c)
        Claim   -> check (fromJust (claimModule c))
        Check   -> check (fromJust (mainModule c))
        Modes   -> modes dir home (tools </> "reader") builtins
        Compile -> do
          o <- run dir home agda (settings ++ ["--compile", fromJust (mainModule c) ++ ".agda"]) ""
          there <- doesFileExist (dir </> fromJust (mainModule c))
          -- What GHC says about its progress has no part in a verdict, and its order varies.
          pure $ case (code o, there) of
            (0, True)  -> Outcome 0 "compiled\n"
            (0, False) -> Outcome 1 ("no program was made\n" ++ output o)
            _          -> o
        Run     -> run dir home (dir </> fromJust (mainModule c)) [] ""
      go _ [] = pure []
      go (Just failed) (s : rest) = (Record name p c s (NotReached failed) :) <$> go (Just failed) rest
      go Nothing (s : rest) = do
        o <- try s
        let said = replaceAll dataDir "$AGDA" (replaceAll dir "$DIR" (output o))
        (Record name p c s (Exit (code o) said) :) <$> go (if code o == 0 then Nothing else Just s) rest
  go Nothing (stagesOf c)
  where intercalateDash = foldr1 (\ a b -> a ++ "-" ++ b)

-- | What Agda recorded about every module that it checked in this directory. An import that is neither among them nor one of
-- Agda's own modules, or a fact that isn't understood, becomes a line that the classifier refuses.
modes :: FilePath -> FilePath -> FilePath -> FilePath -> IO Outcome
modes dir home reader builtins = do
  files <- sort <$> interfacesUnder dir
  -- Interfaces lie beside the sources, or under _build/<version>/agda/ if there is a library file.
  let sources = [dir </> replaceExtension (takeFileName i) ".agda" | i <- files]
  o <- run dir home reader [dir, builtins] (unlines (zipWith (\ i s -> i ++ "\t" ++ s) files sources))
  pure $ if code o /= 0 then o else case parseFacts (output o) of
    Left e -> Outcome 1 e
    Right facts -> Outcome 0 (unlines (map (either ("not understood: " ++) id . line facts) (Map.toList facts)))
  where
    line facts (m, f) = do
      case [i | i <- Set.toList (imports f), i `Map.notMember` facts, take 5 i /= "Agda."] of
        i : _ -> Left (m ++ " imports " ++ i ++ ", of which nothing is recorded")
        [] -> Right ()
      l <- ModeLine m <$> safe f <*> mode f <*> erasure f <*> fatalWarnings f <*> warnsOfIndexedMatch f <*> pure (warnings f)
      Right (showModeLine l)
