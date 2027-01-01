{-# OPTIONS --safe --cubical-compatible #-}

-- What needs three with one first limit doesn't with the next one. That needs two transitions more.
-- expect: UnequalTerms
-- because: 1 != 3 of type Nat
module CA38M.AnyLimit where

open import Kics.Base
open import CA35M.Controls using (yes ; no)
open import CA38M.Kind

its-own : kind-of 3 no (no ∷ no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ yes ∷ []) ≡ both 3
its-own = refl

the-shorter : kind-of 3 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ both 3
the-shorter = refl
