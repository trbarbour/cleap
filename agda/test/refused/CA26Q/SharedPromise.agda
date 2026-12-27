{-# OPTIONS --safe --cubical-compatible #-}

-- A guard over a shared credit, offered with the promise of the reservation.
-- expect: UnequalTerms
-- because: CA23D.Limited.out-of-credit 3 != there of type
module CA26Q.SharedPromise where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (work; move-to; there; suspended)
open import CA25I.Controls using (at-number; long; opens)
open import CA25I.Desk using (tell)
open import CA26Q.Desk
open import CA26Q.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Alone, it comes back.
  accepted : run sharing 8 2 99 (opens list (at-number 3) ∷ tell 0 (work 9) ∷ tell 0 (move-to list) ∷ tell 0 (work 9) ∷ [])
    ≡ (opened 0 3 , (0 , long 3)) ∷ (ok there , (3 , 0)) ∷ free (ok (suspended 3)) ∷ (ok there , (3 , 0)) ∷ []
  accepted = refl

  refused′ : run sharing 8 2 99 (opens list (at-number 3) ∷ tell 0 (work 9) ∷ tell 0 (move-to list) ∷ opens list (at-number 5) ∷ tell 1 (work 9) ∷ tell 0 (work 9) ∷ [])
    ≡ (opened 0 3 , (0 , long 3)) ∷ (ok there , (3 , 0)) ∷ free (ok (suspended 3)) ∷ (opened 1 5 , (0 , long 5)) ∷ (ok there , (5 , 0)) ∷ (ok there , (3 , 0)) ∷ []
  refused′ = refl
