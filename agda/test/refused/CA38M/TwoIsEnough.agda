{-# OPTIONS --safe --cubical-compatible #-}

-- A search with the first limit 2 and the replies no no no yes no yes yes can go on for three transitions. Two don't do.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA38M.TwoIsEnough where

open import Kics.Base
open import CA35M.Controls using (yes ; no)
open import CA38M.Kind

three : kind-of 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ both 3
three = refl

two : kind-of 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ both 2
two = refl
