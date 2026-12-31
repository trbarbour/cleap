{-# OPTIONS --cubical-compatible #-}

-- Step CA36J, the landed bundle client of CA35I as a program. Its only postulate is input and output. No proof is
-- imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA35I.Program using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact program
