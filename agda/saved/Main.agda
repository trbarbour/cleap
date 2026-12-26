{-# OPTIONS --cubical-compatible #-}

-- Saved searches, the isolated driver, and its only postulate: input and output. What it
-- runs is `Saved.Program.program`. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import Saved.Program using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
