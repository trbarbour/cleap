module Main (main) where

import System.Environment (getArgs)
import System.Exit
import System.FilePath ((</>))
import System.IO

import Classify
import Matrix (matrix)
import Roots
import SelfTest

main :: IO ()
main = getArgs >>= \ args -> case args of
  "matrix" : here : scratch : compilers : names@(_ : _) -> matrix here scratch compilers names >>= putStr
  ["classify", file] -> readFile file >>= decide
  "roots" : agdaPath : readerPath : pilotPath : scratch : wanted -> do
    let place = scratch </> "roots"
    result <- audit (Tools agdaPath readerPath pilotPath) place (const (pure ())) wanted
    case result of
      Left e -> stop 2 ("no verdict: " ++ e)
      Right r -> do
        putStr (showReport place r)
        if null (violations r) then hPutStrLn stderr "caf2: these roots are in the compatible core" else stop 1 "a root isn't in the compatible core"
  ["selftest", evidence, verdicts, agdaPath, readerPath, pilotPath, scratch] -> do
    results <- (\ a b -> tokenTests ++ a ++ b) <$> (classifierTests <$> readFile evidence <*> readFile verdicts)
                    <*> rootTests (Tools agdaPath readerPath pilotPath) (scratch </> "selftest")
    mapM_ (putStrLn . \ (name, r) -> either (\ why -> "FAILED  " ++ name ++ ": " ++ why) (const ("ok      " ++ name)) r) results
    let failed = length [() | (_, Left _) <- results]
    if failed == 0 then hPutStrLn stderr ("caf2: all " ++ show (length results) ++ " tests of the two tools passed")
      else stop 1 (show failed ++ " tests of the two tools failed")
  _ -> die "caf2: see run.sh"

stop :: Int -> String -> IO a
stop n why = hPutStrLn stderr ("caf2: " ++ why) >> exitWith (ExitFailure n)

-- | 0: none of the known defects was seen, on complete evidence. 1: a defect, or only a warning in its way. 2: undecided.
decide :: String -> IO ()
decide text = case classify text of
  Left e -> stop 2 ("no verdict, the evidence isn't complete: " ++ e)
  Right findings -> do
    mapM_ (putStrLn . showFinding) findings
    case statusOf findings of
      Clean     -> hPutStrLn stderr "caf2: these known defects weren't seen. That doesn't make the compiler sound"
      HasDefect -> stop 1 "a known defect is there"
      Undecided -> stop 2 "undecided"
