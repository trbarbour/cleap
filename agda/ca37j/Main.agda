{-# OPTIONS --cubical-compatible #-}

-- Step CA37J, the owner and the landed client of CA37J.Desk. Its only postulate is input and
-- output. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA37J.Desk using (either)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact either
