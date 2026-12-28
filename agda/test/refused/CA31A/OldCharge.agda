{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A: the answer for one unit of connector, claimed for two.
-- expect: UnequalTerms
-- because: [] != (0 , 1) ∷ []
module CA31A.OldCharge where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA31A.Stock

accepted : ask-joined 9 4 0 1 1 ≡ outcome ((0 , 1) ∷ []) exhausted
accepted = refl

refused : ask-heavy 9 4 0 1 1 ≡ outcome ((0 , 1) ∷ []) exhausted
refused = refl
