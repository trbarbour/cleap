{-# OPTIONS --safe --cubical-compatible #-}

-- A valid text of the same search, but not the latest one. The owner does nothing.
-- `CA37J.Controls.the-log` ends with the same command for the latest text, and is accepted.
-- expect: UnequalTerms
-- because: nothing != just
module CA37J.OlderText where

open import Kics.Base
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA35I.Bundles using (bundle; bundles)
open import CA37J.Owner
open import CA37J.Controls using (at)

opaque
  unfolding more-counted more-countedᶜ from-list

  goes-on : gave bundles (bundle 1 4 1) 0 (perform bundles (bundle 1 4 1) 0 (holding (at 20) 20) (command list 90 as-needed (just (at 10)) (9 answers-within 99 ∷ []))) ≡ just (at 40)
  goes-on = refl
