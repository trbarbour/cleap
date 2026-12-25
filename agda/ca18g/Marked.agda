{-# OPTIONS --cubical-compatible #-}

-- Step CA18G, CA17C's driver that looks inside, and isn't timed. Its postulates are input and
-- output, and a `mark`. When a marked value is demanded, a label `resume` is counted. For
-- any other label a major collection is made, and the error stream gets the bytes that are
-- live then, and the label. At the end it gets the count.
module Marked where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA18G.Program using (program)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import GHC.Stats (getRTSStats, gc, gcdetails_live_bytes) #-}
{-# FOREIGN GHC import System.IO (stderr) #-}
{-# FOREIGN GHC import System.IO.Unsafe (unsafePerformIO) #-}
{-# FOREIGN GHC import System.Mem (performMajorGC) #-}
{-# FOREIGN GHC import Data.IORef #-}
{-# FOREIGN GHC
calls :: IORef Int
calls = unsafePerformIO (newIORef 0)
{-# NOINLINE calls #-}

mark :: () -> T.Text -> a -> a
mark _ s a = unsafePerformIO (note >> return a)
  where
  note
    | s == T.pack "resume" = modifyIORef' calls (+ 1)
    | otherwise = do
        T.length s `seq` performMajorGC
        live <- gcdetails_live_bytes . gc <$> getRTSStats
        T.hPutStrLn stderr (T.pack ("mark " ++ show live ++ " ") <> s)
{-# NOINLINE mark #-}

answer :: (T.Text -> T.Text) -> IO ()
answer f = do
  T.interact f
  n <- readIORef calls
  T.hPutStrLn stderr (T.pack ("resumed " ++ show n))
  #-}
postulate
  interact : (String → String) → IO ⊤
  mark     : {B : Set} → String → B → B
{-# COMPILE GHC interact = answer #-}
{-# COMPILE GHC mark = \ _ -> mark () #-}

main : IO ⊤
main = interact (program mark)
