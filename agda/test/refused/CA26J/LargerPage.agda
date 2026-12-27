{-# OPTIONS --safe --cubical-compatible #-}

-- The exchange at the first place shows for one transition. For two the pages are equal.
-- expect: UnequalTerms
-- because: 7 ∷ [] != [] of type
module CA26J.LargerPage where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (compressed; moreᶜ)
open import CA26J.Controls using (regular)
open import CA26J.Pairs using (shown)
open import CA26J.Reached using (at-place)

opaque
  unfolding more moreᶜ

  accepted : shown compressed 1 1 (at-place compressed regular) ≡ ([] , cut)
  accepted = refl

  refused : shown compressed 2 2 (at-place compressed regular) ≡ ([] , cut)
  refused = refl
