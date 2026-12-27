{-# OPTIONS --safe --cubical-compatible #-}

-- The texts at the cap, promised without a reservation.
-- expect: UnequalTerms
-- because: unpaid 2 != its-text
module CA27Q.NoReservation where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (work; there)
open import CA25I.Controls using (at-number; opens)
open import CA25I.Desk using (tell; text-of)
open import CA26Q.Desk using (sharing)
open import CA27Q.Shared
open import CA27Q.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  -- With enough for both.
  accepted : run sharing 3 8 0 2 Unreserved ≡ in-place 0 3 ∷ in-place 1 5 ∷ again 5 (ok there) ∷ no-more ∷ text-at 1 0 5 ∷ text-at 0 3 3 ∷ []
  accepted = refl

  refused′ : run sharing 3 6 0 2 Unreserved ≡ in-place 0 3 ∷ in-place 1 5 ∷ again 5 (ok there) ∷ no-more ∷ text-at 1 0 5 ∷ text-at 0 1 3 ∷ []
  refused′ = refl
