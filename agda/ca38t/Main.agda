{-# OPTIONS --cubical-compatible #-}

-- Step CA38T, CA38T.Desk as a program. Its only postulate is input and
-- output. It imports no proof of this step.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA38T.Desk using (either)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact either
