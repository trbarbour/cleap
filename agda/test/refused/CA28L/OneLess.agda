{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, refused: 2 isn't enough for the first solution of 4 with ones and twos.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA28L.OneLess where

open import Kics.Base
open import CA26S.Line using (prepare)
open import CA28L.Least using (least)

wrong : least 0 1 4 2 (prepare 0 1 4 4 2) 1 ≡ just 2
wrong = refl
