{-# OPTIONS --cubical-compatible #-}

-- Step CA18G, the isolated driver that is timed, and its only postulate: input and output.
-- What it runs is `CA18G.Program.program`, and its marks do nothing.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA18G.Program using (program)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact (program λ _ b → b)
