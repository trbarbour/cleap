{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: 4 != 5 of type Nat
module CA39H.Same where

open import Kics.Base
open import CA39H.Plan
open import CA39H.Controls using (summary)

lo : List Nat → Nat
lo [] = 0
lo (l ∷ _) = l

neighbour : lo (summary (last 8)) ≡ lo (summary (schedule fixed 0 8))
neighbour = refl

refused : lo (summary (last 9)) ≡ lo (summary (schedule fixed 0 9))
refused = refl
