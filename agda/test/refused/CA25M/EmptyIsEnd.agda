{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M: an update without a new answer doesn't say that the search has ended.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA25M.EmptyIsEnd where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA23M.Client using (reply)
open import CA25M.Updates

accepted : follow 0 4 4 2 3 5 (1 ∷ []) ≡ reply [] exhausted ∷ []
accepted = refl

wrong : follow 0 4 4 2 1 3 (1 ∷ []) ≡ reply [] exhausted ∷ []
wrong = refl
