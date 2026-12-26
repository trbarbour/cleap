{-# OPTIONS --cubical-compatible #-}

-- Step CA11J, the isolated driver for the counted requests, and its only postulate: input
-- and output. What it runs is `CA11J.RoundsCountedProgram.program`. No proof is imported.
module Counted where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA11J.RoundsCountedProgram using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
