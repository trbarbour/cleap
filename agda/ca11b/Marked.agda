{-# OPTIONS --cubical-compatible #-}

-- Step CA11B, the isolated driver that counts forced work, and its only postulates:
-- input and output, and a `mark` that takes note of its label when its value is
-- demanded. After the first piece of output, and again at the end, the error stream
-- gets a line with the labels noted since, in the order in which each came first, and
-- how often. The first character of the input is `P` to name each part by its path, or
-- `S` by the side of the root alone.
module Marked where

open import Agda.Builtin.IO
open import Agda.Builtin.List using (List; [])
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Agda.Builtin.String using (String; primStringUncons)
open import Agda.Builtin.Unit
open import CA11B.Demands using (program; Naming; by-path; by-side; Mark)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import Data.IORef #-}
{-# FOREIGN GHC import System.IO (stderr) #-}
{-# FOREIGN GHC import System.IO.Unsafe (unsafePerformIO) #-}
{-# FOREIGN GHC
noted :: IORef [(T.Text, Int)]
noted = unsafePerformIO (newIORef [])
{-# NOINLINE noted #-}

mark :: () -> T.Text -> a -> a
mark _ s a = unsafePerformIO (readIORef noted >>= writeIORef noted . note >> return a)
  where
    note ((l, n) : more) | l == s = let m = n + 1 in m `seq` ((l, m) : more)
    note (one : more) = let rest = note more in rest `seq` (one : rest)
    note [] = [(s, 1)]
{-# NOINLINE mark #-}

tell :: IO ()
tell = do
  labels <- atomicModifyIORef noted (\ l -> ([], l))
  T.hPutStrLn stderr (T.unwords [T.concat [l, T.pack ":", T.pack (show n)] | (l, n) <- labels])

inTurn :: (T.Text -> [T.Text]) -> IO ()
inTurn f = do
  pieces <- fmap f T.getContents
  mapM_ T.putStr (take 1 pieces) >> tell
  mapM_ T.putStr (drop 1 pieces) >> tell
  T.putStr (T.pack "\n")
  #-}
postulate
  in-turn : (String → List String) → IO ⊤
  mark    : {B : Set} → String → B → B
{-# COMPILE GHC in-turn = inTurn #-}
{-# COMPILE GHC mark = \ _ -> mark () #-}

named : String → List String
named input with primStringUncons input
... | just ('P' , rest) = program mark by-path rest
... | just ('S' , rest) = program mark by-side rest
... | _                 = []

main : IO ⊤
main = in-turn named
