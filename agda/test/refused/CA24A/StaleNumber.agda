{-# OPTIONS --safe --cubical-compatible #-}

-- The guard that compares the credit with the number given at first, after a page.
-- expect: UnequalTerms
-- because: != declined 7 6 of type Seen Nat
module CA24A.StaleNumber where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list; compressed)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited hiding (refused)
open import CA23D.Controls using (one)
open import CA24A.Declining
open import CA24A.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  events : List Event
  events = work 5 ∷ one ∷ move-to compressed ∷ []

  accepted : seen-by when-ready pairs list 5 11 events ≡ (passed there , 5) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ (declined 7 6 , 0) ∷ []
  accepted = refl

  refused : stale-by pairs list 5 11 events ≡ (passed there , 5) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ (declined 7 6 , 0) ∷ []
  refused = refl
