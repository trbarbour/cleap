{-# OPTIONS --safe --cubical-compatible #-}

-- The guard that compares too late, offered with the page that the right one still has.
-- expect: UnequalTerms
-- because: suspended 5 != answered (7 ∷ []) 7 cut of type Shown Nat
module CA24A.SessionLost where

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
  events = work 9 ∷ move-to compressed ∷ one ∷ []

  accepted : seen-by when-ready pairs list 5 9 events ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  accepted = refl

  refused : late-by pairs list 5 9 events ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  refused = refl
