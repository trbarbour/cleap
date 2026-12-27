{-# OPTIONS --safe --cubical-compatible #-}

-- A declined move, taken for the verdict that the number is wrong.
-- expect: UnequalTerms
-- because: declined 9 3 != passed no-such-number of type
module CA25T.DeclinedIsRefused where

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

  accepted : ask 12 as-stored list 10 events ≡ saw ((passed no-such-number , 9) ∷ (passed no-such-number , 0) ∷ [] , nothing)
  accepted = refl

  refused : ask 12 as-stored list 9 events ≡ saw ((passed there , 9) ∷ (passed no-such-number , 0) ∷ [] , stored 9)
  refused = refl
