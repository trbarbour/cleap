{-# LANGUAGE LambdaCase #-}
-- What a log shows, and what it doesn't. Every path that isn't recognised ends in `Inconclusive`, and a log that isn't
-- complete gets no verdicts at all.
module Classify (Verdict (..), Finding (..), classify, showFinding, Status (..), statusOf, diagnostics) where

import Data.Char (isAlpha, isAlphaNum, isDigit)
import Data.List (intercalate, isPrefixOf, nub, sort, stripPrefix, tails, (\\))
import Data.Maybe (fromMaybe, listToMaybe, mapMaybe)

import Evidence
import Text (splitOn)

data Verdict
  = Reproduced String     -- ^ the compiler accepted a false claim, and for a program printed the other value
  | Barred String         -- ^ refused only because a warning is an error. The unsound rule is still there
  | Excluded String       -- ^ refused at the step at fault, with the diagnostic known from the fix
  | Inconclusive String   -- ^ anything else
  deriving (Eq, Show)

data Finding = Finding { on :: String, under :: Policy, about :: Defect, verdict :: Verdict }
  deriving (Eq, Show)

-- | Of a whole log, by the worst finding. Only `Clean` may be read as "none of the known defects was seen".
data Status = Clean | HasDefect | Undecided
  deriving (Eq, Show)

statusOf :: [Finding] -> Status
statusOf fs
  | null fs || or [True | Finding { verdict = Inconclusive _ } <- fs] = Undecided
  | all isExcluded fs = Clean
  | otherwise = HasDefect
  where isExcluded f = case verdict f of Excluded _ -> True; _ -> False

showFinding :: Finding -> String
showFinding (Finding c p d v) = intercalate "\t" $ [c, show p, show d] ++ case v of
  Reproduced s   -> ["reproduced", s]
  Barred s       -> ["barred by a warning", s]
  Excluded s     -> ["excluded", s]
  Inconclusive s -> ["inconclusive", s]

classify :: String -> Either String [Finding]
classify text = do
  (compilers, records) <- readLog text
  let wanted = [(c, p, k, s) | c <- compilers, (p, k, s) <- inventory]
      found = [(compiler r, policy r, case_ r, stage r) | r <- records]
      name (c, p, k, s) = unwords [c, show p, caseName k, show s]
  case (nub compilers == compilers, found \\ nub found, wanted \\ found, found \\ wanted) of
    (False, _, _, _)  -> Left "a compiler is named twice"
    (_, x : _, _, _)  -> Left ("recorded twice: " ++ name x)
    (_, _, x : _, _)  -> Left ("not recorded: " ++ name x)
    (_, _, _, x : _)  -> Left ("recorded, but not asked for: " ++ name x)
    _ -> Right [judge c p d (of_ records c p) | c <- compilers, p <- every, d <- every]
  where of_ records c p k = [(stage r, result r) | r <- records, compiler r == c, policy r == p, case_ r == k]

judge :: String -> Policy -> Defect -> (Case -> [(Stage, Result)]) -> Finding
judge c p d evidence = Finding c p d $ case mapMaybe broken every of
  (control, why) : _ -> Inconclusive ("the control " ++ show control ++ " is broken: " ++ why)
  [] -> either Inconclusive id (defect p d =<< course p (Bad d) (evidence (Bad d)))
  where broken k = either (Just . (,) k) (const Nothing) (course p (Good k) (evidence (Good k)) >>= controlHolds p k)

-- | How far a case came.
data Course = Through (Maybe String) | Stopped Stage Int String
  deriving (Eq, Show)

-- | The stages in order: success up to some stage, and after a failure nothing. A crash of Agda, of GHC or of the program
-- isn't a refusal: Agda ends with 42 when it refuses a program.
course :: Policy -> Case -> [(Stage, Result)] -> Either String Course
course p c = go Nothing
  where
    go printed [] = Right (Through printed)
    go printed ((s, Exit 0 out) : rest) = do
      case s of
        Modes   -> modesAsExpected p c out
        Compile -> if out == "compiled\n" then Right () else Left "Compile doesn't say that there is a program"
        Run     -> Right ()
        -- An accepted module that wasn't checked in this very run counts for nothing.
        _       -> if any (("Checking " ++ checkedIn s ++ " (") `isPrefixOf`) (lines out) then Right () else Left (show s ++ " doesn't say that the module was checked")
      go (if s == Run then Just out else printed) rest
    go _ ((s, Exit n out) : rest)
      | any (/= NotReached s) (map snd rest) = Left (show s ++ " failed, and a later stage is recorded as tried")
      | s `elem` [Source, Claim, Check] && n == 42 = Right (Stopped s n out)
      | otherwise = Left (show s ++ " ended with exit code " ++ show n)
    go _ ((s, NotReached _) : _) = Left (show s ++ " wasn't tried, though nothing before it failed")
    checkedIn = \case
      Source -> sourceModule c
      Claim  -> fromMaybe "?" (claimModule c)
      _      -> fromMaybe "?" (mainModule c)

-- | Each module of the case once, no other, and each with the options that it should have.
modesAsExpected :: Policy -> Case -> String -> Either String ()
modesAsExpected p c out = do
  mapM_ line (lines out)
  let found = sort [moduleName m | Just m <- map readModeLine (lines out)]
  if found == modulesOf c then Right () else Left ("the modes are of the modules " ++ unwords found ++ ", not of " ++ unwords (modulesOf c))
  where
    line l = case readModeLine l of
      Nothing -> Left ("a mode isn't understood: " ++ l)
      Just m
        | expectedMode (moduleName m) /= Just (isSafe m, inMode m, hasErasure m) -> Left ("unexpected mode: " ++ l)
        | fatal m /= (p == Strict) || warnsOfMatch m /= (p == Strict) -> Left ("not the " ++ show p ++ " policy: " ++ l)
        | not (null (given m)) -> Left ("a warning was given: " ++ l)
        | otherwise -> Right ()

controlHolds :: Policy -> Control -> Course -> Either String ()
controlHolds p k c = case (k, c) of
  -- The barrier is blunt: under the strict policy this valid program is refused as well.
  (ErasedMatchInErased, Stopped Source _ out)
    | p == Strict, diagnostics out == [("UnsupportedIndexedMatch", "ErasedMatchInErased.agda", 12)] -> Right ()
  (ErasedMatchInErased, Through Nothing) | p == Diagnostic -> Right ()
  (Explicit, Through (Just "false\n")) -> Right ()
  (Explicit, Through o)                -> Left ("it printed " ++ show o)
  (_, Through Nothing) | k /= ErasedMatchInErased -> Right ()
  (_, Through _)                       -> Left "it was accepted, unlike before"
  (_, Stopped s _ out)                 -> Left (show s ++ " was refused, " ++ showDiagnostics out)

defect :: Policy -> Defect -> Course -> Either String Verdict
defect p d = \case
  Through printed -> case (mainModule (Bad d), printed) of
    (Nothing, Nothing)       -> Right (Reproduced "the claim that true is false was accepted")
    (Just _, Just "true\n")  -> Right (Reproduced "proved false, prints true")
    (Just _, Just "false\n") -> Left "the program was accepted, and its answer agrees with the proof"
    (_, o)                   -> Left ("unexpected output " ++ show o)
  Stopped Source _ out
    | p == Strict, d == I6990, diagnostics out == [("UnsupportedIndexedMatch", "ErasedMatch.agda", 13)]
        -> Right (Barred (showDiagnostics out))
    | Just known <- fixedBy d, diagnostics out == [known] -> Right (Excluded (showDiagnostics out))
    | otherwise -> Left ("refused for another reason, " ++ showDiagnostics out)
  Stopped s _ out -> Left (show s ++ " was refused, " ++ showDiagnostics out)

-- | The refusal that each fix gives (CAF1's recorded/observed.txt). For issue 6990 no fix is known, so no refusal of it
-- can be recognised: a person has to look, and to add it here.
fixedBy :: Defect -> Maybe (String, String, Int)
fixedBy = \case
  I6990      -> Nothing
  I9032      -> Just ("UnequalTerms", "I9032.agda", 21)
  I9031      -> Just ("UnequalTypes", "GlueSmall.agda", 10)
  I8974Glue  -> Just ("UnequalTerms", "I8974Glue.agda", 15)
  I8974HComp -> Just ("UnequalTerms", "I8974HComp.agda", 21)

showDiagnostics :: String -> String
showDiagnostics out = case diagnostics out of
  [] -> "without a diagnostic that is understood"
  ds -> intercalate ", " [name ++ " at " ++ file ++ ":" ++ show line | (name, file, line) <- ds]

-- | The errors and warnings in Agda's output: name, file without directory, line.
diagnostics :: String -> [(String, String, Int)]
diagnostics = sort . nub . mapMaybe one . lines
  where
    one l = do
      (place, rest) <- listToMaybe [(take n l, r) | (n, t) <- zip [0 ..] (tails l), Just r <- [stripPrefix ": error: [" t, stripPrefix ": warning: -W[no]" t]]
      file : line : _ <- Just (splitOn ':' (last (splitOn '/' place)))
      let name = takeWhile (\ c -> isAlphaNum c || c == '.') rest
          number = takeWhile isDigit line
      if any isAlpha name && not (null number) then Just (name, file, read number) else Nothing
