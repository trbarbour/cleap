{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: x is up to 2, and "no" at the depth 0 is taken for "y isn't 1" in every branch.
-- expect: UnequalTerms
-- because: 2 != 1
module CA36C.OneDepthForAll where

open import Kics.Base
open import CA31A.Stock using (no)
open import CA35C.Asked
open import CA36C.Controls using (x≤1)
open import CA36C.Presets

accepted : Expresses x≤1 second 1 2 (0 , no)
accepted = refl , refl

refused : Expresses [] second 1 2 (0 , no)
refused = refl , refl , refl
