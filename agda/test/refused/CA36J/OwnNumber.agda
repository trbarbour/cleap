{-# OPTIONS --safe --cubical-compatible #-}

-- The second process added 10 transitions to the 10 of the first one. The third one is allowed 10,
-- and needs all 20: a number counts from the start of the search. `CA36J.Controls.history` is the neighbour that is accepted.
-- expect: UnequalTerms
-- because: missing 10 != there
module CA36J.OwnNumber where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA22M.Client using (answered; there)
open import CA35I.Bundles
open import CA36J.Stops
open import CA36J.Controls using (at)

opaque
  unfolding more-counted more-countedᶜ from-list

  history : Kept bundles (bundle 1 4 1) 0 (9 answers-within 10 ∷ 1 answers-within 99 ∷ 9 answers-within 99 ∷ [])
    (answered [] 10 cut ∷ there ∷ answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ []) (at 40)
  history = and-again (and-again (begun list (9 answers-within 10 ∷ []) {at 10} refl)
    list 90 (10 ∷ []) (1 answers-within 99 ∷ []) {at 20} refl tt refl)
    list 90 (10 ∷ []) (9 answers-within 99 ∷ []) {at 40} refl tt refl
