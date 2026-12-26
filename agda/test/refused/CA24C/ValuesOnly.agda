{-# OPTIONS --safe --cubical-compatible #-}

-- The same next answer in two places, on different stores, for a reader who learns where
-- answers come from.
-- expect: UnequalTerms
-- because: [] != true ∷ []
module CA24C.ValuesOnly where

open import Kics.Base
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores
open import CA23C.Controls using (sevens)
open import CA23C.Origins using (labelled)
open import CA24C.Observed
open import CA24C.Controls using (place)

opaque
  unfolding more moreᶜ

  accepted : notes list 1 (place list 2 sevens 1) ≡ notes compressed 1 (place compressed 2 sevens 3)
  accepted = refl

  refused : notes list 1 (place list 2 (labelled [] sevens) 1) ≡ notes compressed 1 (place compressed 2 (labelled [] sevens) 3)
  refused = refl
