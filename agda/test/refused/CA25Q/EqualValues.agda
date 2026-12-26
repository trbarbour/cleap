{-# OPTIONS --safe --cubical-compatible #-}

-- The compressed store before the second answer and the list before the fourth. The values
-- are equal, and the evidence isn't.
-- expect: UnequalTerms
-- because: [] != false ∷ []
module CA25Q.EqualValues where

open import Kics.Base
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (list; compressed; moreᶜ)
open import CA25Q.Controls

opaque
  unfolding more moreᶜ

  accepted : values-only compressed draws (after 1 2) 1 ≡ values-only list draws (after 3 0) 1
  accepted = refl

  refused : with-paths compressed draws (after 1 2) 1 ≡ with-paths list draws (after 3 0) 1
  refused = refl
