{-# OPTIONS --cubical-compatible #-}

-- Step CA25J, the isolated driver. Its only postulates are input and output. What it runs
-- is `CA25J.Program.talk`. No proof is imported.
--
-- With an argument it also collects all garbage at each pause, and writes on the standard
-- error how many bytes are still in use there: what is kept between two calls. That needs
-- the option -T of GHC's runtime.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA25J.Program using (Talk; ended; says; at-pause; talk)

{-# FOREIGN GHC
import qualified Data.Text.IO as T
import GHC.Stats (gc, gcdetails_live_bytes, getRTSStats)
import System.Environment (getArgs)
import System.IO (hPrint, stderr)
import System.Mem (performMajorGC)

weighing :: IO ()
weighing = do
  asked <- getArgs
  if null asked then pure () else performMajorGC >> getRTSStats >>= hPrint stderr . gcdetails_live_bytes . gc
#-}
postulate
  after : {A B : Set} → IO A → (A → IO B) → IO B
  input : IO String
  print : String → IO ⊤
  weigh : IO ⊤
{-# COMPILE GHC after = \ _ _ -> (>>=) #-}
{-# COMPILE GHC input = T.getContents #-}
{-# COMPILE GHC print = T.putStr #-}
{-# COMPILE GHC weigh = weighing #-}

driven : Talk → IO ⊤
driven ended           = print ""
driven (says text on)  = after (print text) λ _ → driven on
driven (at-pause rest) = after weigh λ _ → driven rest

main : IO ⊤
main = after input λ text → driven (talk text)
