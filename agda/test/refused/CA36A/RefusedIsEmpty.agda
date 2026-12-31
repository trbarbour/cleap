{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: a contradictory request without a plan is taken for a finished search with no rows.
-- expect: UnequalTerms
-- because: unsupported != complete
module CA36A.RefusedIsEmpty where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete)
open import CA36A.Controls

accepted : user (x-equals 2 ∷ y-equals 2 ∷ not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ complete []
accepted = refl

refused : user (x-equals 1 ∷ x-equals 2 ∷ []) 2 7 0 9 ≡ complete []
refused = refl
