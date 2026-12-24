{-# LANGUAGE LambdaCase #-}
-- The evidence about one compiler: what is run, in which order, and how it is written down. The inventory of what must be
-- there is computed from these types, never from a log.
module Evidence where

import Data.List (sort)
import Text.Read (readMaybe)

import Interfaces (Mode (..))
import Text (splitOn)

-- | How warnings are treated. `Strict` is the pilot's policy, set in a library file as the pilot sets it; `Diagnostic` is
-- that of CAF1's runner, which switches off the one warning about issue 6990.
data Policy = Strict | Diagnostic
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

data Defect = I6990 | I9032 | I9031 | I8974Glue | I8974HComp
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

-- | Valid programs near the defects. A verdict counts only while they behave.
data Control = Explicit | FaceDistinct | SameLevelGlue | LiftedGlue | GlueAgree | ErasedMatchInErased
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

data Case = Bad Defect | Good Control
  deriving (Eq, Ord, Show)

-- | In the order in which they are tried. A stage after one that fails isn't tried.
data Stage
  = Source    -- ^ the module that holds the defect or the control is checked
  | Claim     -- ^ a separate module that states the expected value is checked against it
  | Check     -- ^ the program that prints the value is checked
  | Modes     -- ^ what Agda recorded about each module: safety, Cubical mode, erasure, warnings
  | Compile   -- ^ the program is compiled with MAlonzo and GHC
  | Run       -- ^ it is run
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

data Result
  = Exit Int String     -- ^ exit code, and all output, with the working directory written as $DIR
  | NotReached Stage    -- ^ because this earlier stage failed
  deriving (Eq, Show)

data Record = Record { compiler :: String, policy :: Policy, case_ :: Case, stage :: Stage, result :: Result }
  deriving (Eq, Show)

every :: (Enum a, Bounded a) => [a]
every = [minBound .. maxBound]

cases :: [Case]
cases = map Bad every ++ map Good every

caseName :: Case -> String
caseName = \case Bad d -> show d; Good c -> show c

readCase :: String -> Maybe Case
readCase s = lookup s [(caseName c, c) | c <- cases]

-- | The module checked in stage `Source`.
sourceModule :: Case -> String
sourceModule = \case
  Bad I6990      -> "I6990Proof"
  Bad I9032      -> "From9032"
  Bad I9031      -> "From9031"
  Bad I8974Glue  -> "From8974Glue"
  Bad I8974HComp -> "From8974HComp"
  Good c         -> show c

claimModule :: Case -> Maybe String
claimModule = \case
  Bad d         -> Just ("Claim" ++ show d)
  Good Explicit -> Just "ClaimExplicit"
  Good _        -> Nothing

mainModule :: Case -> Maybe String
mainModule = \case
  Bad I6990     -> Just "MainI6990"
  Bad I9032     -> Just "MainI9032"
  Good Explicit -> Just "MainExplicit"
  _             -> Nothing

stagesOf :: Case -> [Stage]
stagesOf c = filter wanted every
  where wanted = \case
          Source  -> True
          Claim   -> claimModule c /= Nothing
          Modes   -> True
          _       -> mainModule c /= Nothing

-- | Everything that must be there for one compiler.
inventory :: [(Policy, Case, Stage)]
inventory = [(p, c, s) | p <- every, c <- cases, s <- stagesOf c]

-- | Every module of the fixtures that a case rests on, so that a list of modes with one of them missing isn't believed.
modulesOf :: Case -> [String]
modulesOf c = sort $ [sourceModule c] ++ [m | Just m <- [claimModule c]] ++ concat [[m, "Print"] | Just m <- [mainModule c]] ++ case c of
  Bad I6990                -> ["ErasedMatch", "I6990", "Prelude", "Univalence"]
  Bad I9032                -> ["Consequence", "I9032", "Prelude"]
  Bad I9031                -> ["Consequence", "GlueSmall", "I9031", "Prelude"]
  Bad I8974Glue            -> ["Consequence", "Contractible", "I8974Glue", "Prelude", "Univalence"]
  Bad I8974HComp           -> ["Consequence", "Contractible", "I8974HComp", "Prelude", "Univalence"]
  Good Explicit            -> ["Prelude", "Univalence"]
  Good FaceDistinct        -> ["Prelude"]
  Good SameLevelGlue       -> ["Prelude", "Univalence"]
  Good LiftedGlue          -> ["Prelude", "Univalence"]
  Good GlueAgree           -> ["Contractible", "Prelude", "Univalence"]
  Good ErasedMatchInErased -> []

-- | Safety, mode and erasure of the modules of all cases. A log that says otherwise isn't believed.
expectedMode :: String -> Maybe (Bool, Mode, Bool)
expectedMode m
  | m `elem` ["MainI6990", "MainI9032", "MainExplicit", "Print"] = Just (False, Erased, True)
  | m `elem` ["ErasedMatch", "ErasedMatchInErased"] = Just (True, Compatible, True)
  | m `elem` erased = Just (True, Erased, True)
  | m `elem` full = Just (True, Full, False)
  | otherwise = Nothing
  where
    erased = ["Consequence", "Explicit", "I6990", "I6990Proof", "From9032", "From9031", "From8974Glue", "From8974HComp"]
      ++ [m' | Just m' <- map claimModule cases]
    full = [ "Prelude", "Univalence", "Contractible", "FaceDistinct", "GlueAgree", "GlueSmall", "SameLevelGlue", "LiftedGlue"
           , "I9032", "I9031", "I8974Glue", "I8974HComp" ]

-- | One line of stage `Modes`.
data ModeLine = ModeLine
  { moduleName :: String, isSafe :: Bool, inMode :: Mode, hasErasure :: Bool, fatal :: Bool, warnsOfMatch :: Bool, given :: [String] }
  deriving (Eq, Show)

showModeLine :: ModeLine -> String
showModeLine l = unwords
  [moduleName l, show (isSafe l), show (inMode l), show (hasErasure l), show (fatal l), show (warnsOfMatch l), show (sort (given l))]

readModeLine :: String -> Maybe ModeLine
readModeLine s = case words s of
  m : a : b : c : d : e : [w] -> ModeLine m <$> readMaybe a <*> readMaybe b <*> readMaybe c <*> readMaybe d <*> readMaybe e <*> readMaybe w
  _ -> Nothing

-- The log: a first line with the compilers, a line for each record, a last line with their number.

showLog :: [String] -> [Record] -> String
showLog compilers rs = unlines $ ("caf2-evidence-1\t" ++ unwords compilers) : map line rs ++ ["end\t" ++ show (length rs)]
  where line r = concatMap (++ "\t") [compiler r, show (policy r), caseName (case_ r), show (stage r)] ++ showResult (result r)
        showResult = \case Exit n out -> "exit\t" ++ show n ++ "\t" ++ show out; NotReached s -> "not-reached\t" ++ show s

readLog :: String -> Either String ([String], [Record])
readLog text = case lines text of
  first : rest@(_ : _)
    | ["caf2-evidence-1", names] <- splitOn '\t' first, compilers@(_ : _) <- words names
    , ["end", n] <- splitOn '\t' (last rest), last text == '\n' -> do
        rs <- mapM record (init rest)
        if readMaybe n == Just (length rs) then Right (compilers, rs) else Left "the log is cut: its last line gives another number of records"
  _ -> Left "the log is empty or cut"
  where
    record line = maybe (Left ("a line isn't understood: " ++ take 120 line)) Right $ case splitOn '\t' line of
      name : p : c : s : r -> Record name <$> readMaybe p <*> readCase c <*> readMaybe s <*> readResult r
      _ -> Nothing
    readResult = \case
      ["exit", n, out]   -> Exit <$> readMaybe n <*> readMaybe out
      ["not-reached", s] -> NotReached <$> readMaybe s
      _ -> Nothing
