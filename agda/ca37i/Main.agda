{-# OPTIONS --cubical-compatible #-}

-- Step CA37I, the releases of CA37I.Adapter. Its only postulate is input and
-- output. Of the proofs only CA36I.Frozen is imported, which has to be accepted for a program.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA37I.Adapter using (releases)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact releases
