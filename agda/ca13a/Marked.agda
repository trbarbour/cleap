{-# OPTIONS --cubical-compatible #-}

-- Step CA13A, the isolated driver that shows forced work, and its only postulates: input and output, and a `mark` that
-- notes its label when its value is demanded. After the first piece of output, and again at the end, the error stream
-- gets a line: with the input's first character `P` the labels since then, in order, and with `N` their number.
module Marked where

open import Agda.Builtin.IO
open import Agda.Builtin.List using (List; [])
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Agda.Builtin.String using (String; primStringUncons)
open import Agda.Builtin.Unit
open import CA13A.Demands using (program; by-path; counted; Mark)

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import Data.IORef #-}
{-# FOREIGN GHC import System.IO (stderr) #-}
{-# FOREIGN GHC import System.IO.Unsafe (unsafePerformIO) #-}
{-# FOREIGN GHC
noted :: IORef (Int, [T.Text])
noted = unsafePerformIO (newIORef (0, []))
{-# NOINLINE noted #-}

mark :: () -> T.Text -> a -> a
mark _ s a = unsafePerformIO (modifyIORef' noted note >> return a)
  where note (n, labels) = let m = n + 1; more = if T.compareLength s 1 == GT || n == 0 then s : labels else labels in m `seq` more `seq` (m, more)
{-# NOINLINE mark #-}

tell :: IO ()
tell = do
  (n, labels) <- atomicModifyIORef noted (\ l -> ((0, []), l))
  T.hPutStrLn stderr (T.unwords (T.pack (show n) : reverse labels))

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
... | just ('N' , rest) = program mark counted rest
... | _                 = []

main : IO ⊤
main = in-turn named
