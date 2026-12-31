{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36Q: a request that no guard says is taken for one without rows.
-- expect: UnequalTerms
-- because: unsupported != complete []
module CA36Q.RefusedIsEmpty where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete)
open import CA36Q.Controls using (user)

accepted : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 4 0 9 ≡ complete []
accepted = refl

refused : user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 4 0 9 ≡ complete []
refused = refl
