{-# OPTIONS --safe --cubical-compatible #-}

-- A check that takes a number past the end of the search, since the search is over by then. `deep` has 9 transitions with the
-- first limit 1, and 10 is no number of it.
-- expect: UnequalTerms
-- because: no-such-number != there
module CA22M.OverrunTaken where

open import Kics.Base
open import CA11J.RoundsStores using (compressed)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22M.Client
open import CA22M.Controls using (from)

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : from deep compressed 10 (allow 10 ∷ []) ≡ no-such-number ∷ []
  accepted = refl

  taken-there : from deep compressed 10 (allow 10 ∷ []) ≡ there ∷ []
  taken-there = refl
