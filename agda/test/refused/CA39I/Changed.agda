{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Replay cannot accept 19 in place of 20.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA39I.Changed where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA37J.Owner using (nothing-yet)
open import CA39I.Controls using (verify; q₁; first)

opaque
  unfolding more-counted more-countedᶜ from-list

  neighbour : verify q₁ nothing-yet first "0,1 | 20 cut\n" ≡ true
  neighbour = refl

  refused : verify q₁ nothing-yet first "0,1 | 19 cut\n" ≡ true
  refused = refl
