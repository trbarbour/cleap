{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37F: for each three of five blocks the numbers are 1 + 1 against 2, and it is claimed that a tuple is in all five.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA37F.EqualityIsEnough where

open import Kics.Base
open import CA37F.Anchor using (Found ; found ; first-one)
open import CA37F.Controls using (looked ; chain ; three-are-needed)

private
  is-found : {n : Nat} → Maybe (Found n) → Bool
  is-found nothing  = false
  is-found (just _) = true

neighbour : is-found (looked three-are-needed 100 first-one (3 ∷ [])) ≡ true
neighbour = refl

refused : is-found (looked (chain false) 100 first-one (3 ∷ [])) ≡ true
refused = refl
