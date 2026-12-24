{-# OPTIONS --cubical-compatible #-}

-- Step CA10B, the isolated driver, and its only postulates: input and output, and
-- a `report` that writes its label to the error stream when its value is demanded.
-- The programs are in CA10B.Observe, which is checked with --safe.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA10B.Observe using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import System.IO (stderr) #-}
{-# FOREIGN GHC import System.IO.Unsafe (unsafePerformIO) #-}
{-# FOREIGN GHC
report :: () -> T.Text -> a -> a
report _ s a = unsafePerformIO (T.hPutStr stderr (T.cons ' ' s) >> return a)
{-# NOINLINE report #-}
  #-}
postulate
  interact : (String → String) → IO ⊤
  report   : {A : Set} → String → A → A
{-# COMPILE GHC interact = T.interact #-}
{-# COMPILE GHC report = \ _ -> report () #-}

main : IO ⊤
main = interact (program report)
