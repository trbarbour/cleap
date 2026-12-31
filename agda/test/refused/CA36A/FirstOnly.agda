{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: CA35B's plan, which takes the first exclusion only, is taken for the selection.
-- expect: UnequalTerms
-- because: unsupported != complete
module CA36A.FirstOnly where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete)
open import CA36A.Controls

accepted : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])
accepted = refl

refused : before (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])
refused = refl
