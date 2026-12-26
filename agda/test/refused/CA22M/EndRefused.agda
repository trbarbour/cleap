{-# OPTIONS --safe --cubical-compatible #-}

-- A check that takes the end of the search for an overrun. `deep` has 9 transitions with the
-- first limit 1, and 9 is a number of it.
-- expect: UnequalTerms
-- because: there != no-such-number
module CA22M.EndRefused where

open import Kics.Base
open import CA11J.RoundsStores using (compressed)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22M.Client
open import CA22M.Controls using (from)

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : from deep compressed 9 (allow 9 ∷ []) ≡ there ∷ []
  accepted = refl

  refused-there : from deep compressed 9 (allow 9 ∷ []) ≡ no-such-number ∷ []
  refused-there = refl
