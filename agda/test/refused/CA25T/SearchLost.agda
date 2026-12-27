{-# OPTIONS --safe --cubical-compatible #-}

-- CA24O's search without the guard, offered with the text that the guarded one still has.
-- expect: UnequalTerms
-- because: snd (unguarded events 3 3) !=
module CA25T.SearchLost where

open import Kics.Base
open import CA11J.RoundsStores using (list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited hiding (refused)
open import CA24A.Declining using (passed; declined)
open import Saved.Header using (as-stored)
open import CA25T.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  events : List Event
  events = work 9 ∷ move-to compressed ∷ []

  accepted : ask 3 as-stored list 3 events ≡ saw ((passed there , 3) ∷ (declined 3 0 , 0) ∷ [] , stored 3)
  accepted = refl

  refused : snd (unguarded events 3 3) ≡ stored 3
  refused = refl
