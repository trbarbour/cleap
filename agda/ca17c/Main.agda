{-# OPTIONS --cubical-compatible #-}

-- Step CA17C, the isolated driver that is timed, and its only postulate: input and output.
-- What it runs is `CA17C.Program.program`, and its marks do nothing.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA17C.Program using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact (program λ _ b → b)
