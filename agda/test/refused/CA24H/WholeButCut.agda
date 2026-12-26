{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H: the list can be whole while the search still has something to look at.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA24H.WholeButCut where

open import Kics.Base
open import Kics.Runtime using (outcome; cut; exhausted)
open import CA24H.Even

accepted : direct 2 2 2 4 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []) exhausted
accepted = refl

wrong : direct 3 4 4 7 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) exhausted
wrong = refl
