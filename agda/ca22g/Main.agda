{-# OPTIONS --cubical-compatible #-}

-- Step CA22G, the isolated driver, and its only postulate: input and output. What it
-- runs is `CA22G.Program.program`, a function from the input to what is printed.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA22G.Program using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
