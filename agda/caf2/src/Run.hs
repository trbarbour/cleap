-- Running other programs: everything they say is kept, and nothing of the user's settings reaches them.
module Run (Outcome (..), run, copyInto, parallel, agdaFiles, interfacesUnder) where

import Control.Concurrent (forkFinally)
import Control.Concurrent.MVar
import Control.Concurrent.QSem
import Control.Exception (bracket_, throwIO)
import Control.Monad (filterM, forM, unless)
import GHC.Conc (getNumProcessors)
import System.Directory
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.FilePath
import System.Process

data Outcome = Outcome { code :: Int, output :: String }

-- | run <directory> <home> <program> <arguments> <standard input>
run :: FilePath -> FilePath -> FilePath -> [String] -> String -> IO Outcome
run dir home program args input = do
  kept <- forM ["PATH", "LANG", "LOCALE_ARCHIVE", "NIX_CC", "NIX_BINTOOLS"] $ \ v -> fmap ((,) v) <$> lookupEnv v
  (exit, out, err) <- readCreateProcessWithExitCode
    (proc program args) { cwd = Just dir, env = Just (("HOME", home) : [kv | Just kv <- kept]) } input
  pure (Outcome (case exit of ExitSuccess -> 0; ExitFailure n -> n) (out ++ err))

-- | Files and directories, without links (which could lead out of the copy) and without anything that Agda left behind.
copyInto :: FilePath -> FilePath -> IO ()
copyInto to from = do
  link <- pathIsSymbolicLink from
  unless (not link) $ ioError (userError (from ++ " is a link"))
  directory <- doesDirectoryExist from
  let target = to </> takeFileName from
  if directory
    then unless (takeFileName from `elem` ["_build", "MAlonzo"]) $ do
      createDirectory target
      listDirectory from >>= mapM_ (copyInto target . (from </>))
    else unless (takeExtension from == ".agdai") $ copyFile from target >> getPermissions target >>= setPermissions target . setOwnerWritable True

-- | As many at a time as there are processors, results in order. The first failure is raised at the end.
parallel :: [IO a] -> IO [a]
parallel tasks = do
  slots <- getNumProcessors >>= newQSem
  boxes <- forM tasks $ \ t -> do
    box <- newEmptyMVar
    _ <- forkFinally (bracket_ (waitQSem slots) (signalQSem slots) t) (putMVar box)
    pure box
  forM boxes (\ b -> takeMVar b >>= either throwIO pure)

under :: (FilePath -> Bool) -> FilePath -> IO [FilePath]
under wanted dir = do
  entries <- map (dir </>) <$> listDirectory dir
  files <- filterM doesFileExist entries
  directories <- filterM doesDirectoryExist entries
  (filter wanted files ++) . concat <$> mapM (under wanted) directories

agdaFiles, interfacesUnder :: FilePath -> IO [FilePath]
agdaFiles = under ((== ".agda") . takeExtension)
interfacesUnder = under ((== ".agdai") . takeExtension)
