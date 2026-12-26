{-# OPTIONS --safe --cubical-compatible #-}

-- An answer after the replay, taken for an equal one that was delivered before it. Both
-- are the value (2 , 0), and their places from the beginning of the search are 3 and 1.
-- expect: UnequalTerms
-- because: 3 != 1 of type Nat
module CA21C.OtherPage where

open import Kics.Base
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.RoundsStores
open import CA11J.RoundsStoresCertified
open import Kics.Outcome using (answers)
open import CA18A.Occurrences using (place)
open import CA19I.Stores
open import CA21C.Controls

opaque
  unfolding more-alike after-it before-it

  accepted : length (page₁ list draws 0 replayed₂ (of 3)) + place (page₂ list draws 0 replayed₂ (of 3)) after-it ≡ 3
  accepted = refl

  refused : length (page₁ list draws 0 replayed₂ (of 3)) + place (page₂ list draws 0 replayed₂ (of 3)) after-it ≡ place (answers (by-rounds-given-in list draws 0 replayed₂)) before-it
  refused = refl
