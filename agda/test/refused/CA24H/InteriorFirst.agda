{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H: at the partial fuel the pairs without a 0 are missing.
-- expect: UnequalTerms
-- because: 0 != 2
module CA24H.InteriorFirst where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA24H.Even

accepted : answers (direct 3 4 4 6) ≡ (3 , 0) ∷ (0 , 3) ∷ []
accepted = refl

wrong : answers (direct 3 4 4 6) ≡ (3 , 0) ∷ (2 , 1) ∷ []
wrong = refl
