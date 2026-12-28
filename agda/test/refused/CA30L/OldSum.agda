{-# OPTIONS --safe --cubical-compatible #-}

-- The sums after a page that made the text longer, offered as those from before it.
-- expect: UnequalTerms
-- because: 44 != 43 of type Nat
module CA30L.OldSum where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA29K.Controls using (last-size)
open import CA30L.Kept
open import CA30L.Compared
open import CA30L.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : sums 3 8 4 (21 + last-size 0 12) 1 Grows ≡ owing 43 8 ∷ owing 43 0 ∷ owing 44 0 ∷ owing 41 0 ∷ owing 0 0 ∷ []
  accepted = refl

  refused′ : sums 3 8 4 (21 + last-size 0 12) 1 Grows ≡ owing 43 8 ∷ owing 43 0 ∷ owing 43 0 ∷ owing 40 0 ∷ owing 0 0 ∷ []
  refused′ = refl
