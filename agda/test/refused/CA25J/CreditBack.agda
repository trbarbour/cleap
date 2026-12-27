{-# OPTIONS --safe --cubical-compatible #-}

-- A move that gives the credit back is no declined move.
-- expect: UnequalTerms
-- because: != declined 5 4 of type CA24A.Declining.Seen Nat
module CA25J.CreditBack where

open import Kics.Base
open import CA11J.RoundsStores using (list; compressed)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (work; move-to; there)
open import CA24A.Declining using (passed; declined)
open import CA25J.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : seen-in pairs list 5 9 (work 9 ∷ move-to compressed ∷ []) ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ []
  accepted = refl

  refused : refreshed-in pairs list 5 9 (work 9 ∷ move-to compressed ∷ []) ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ []
  refused = refl
