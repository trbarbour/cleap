{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: no one guard says the request, and that is taken for "no rows".
-- expect: UnequalTerms
-- because: unsupported != complete [] of type
module CA37B.BeyondIsEmpty where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete; incomplete; unsupported)
open import CA37B.Controls using (user)

accepted : user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 4 0 9 ≡ unsupported
accepted = refl

refused : user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 4 0 9 ≡ complete []
refused = refl
