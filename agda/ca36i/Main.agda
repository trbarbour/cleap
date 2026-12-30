{-# OPTIONS --cubical-compatible #-}

-- Step CA36I, the bundle queries with rows in a known layout. Its only postulate is input and
-- output. Of the proofs only CA36I.Frozen is imported, which has to be accepted for a program.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import CA36I.Variants using (variants)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

main : IO ⊤
main = interact variants
