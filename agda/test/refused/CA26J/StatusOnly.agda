{-# OPTIONS --safe --cubical-compatible #-}

-- The exchange at the last place, asked for exactly the third answer with a large quota: one
-- search is over then, and the other isn't.
-- expect: UnequalTerms
-- because: cut != exhausted of type
module CA26J.StatusOnly where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (list; moreᶜ)
open import CA26J.Controls using (regular; at-last)
open import CA26J.Pairs using (shown)
open import CA26J.Reached using (at-place)

opaque
  unfolding more moreᶜ

  accepted : shown list 4 9 (at-place list at-last) ≡ shown list 4 9 (at-place list regular)
  accepted = refl

  refused : shown list 3 9 (at-place list at-last) ≡ shown list 3 9 (at-place list regular)
  refused = refl
