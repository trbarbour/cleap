{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T: a reference to no place isn't made a miss. The text keeps it, and so its refusal.
-- expect: UnequalTerms
-- because: d2 !=
module CA35T.NowhereIsNoMiss where

open import Kics.Base
open import CA34T.Controls using (at-0 ; at-1 ; all-answers)
open import CA32I.Controls using (fork)
open import CA34T.Once
open import CA35T.Canonical using (normalised ; strictly)
open import CA35T.Controls using (text ; first ; last)

opaque
  unfolding encode decode

  accepted : normalised (text (first ∷ last ∷ []) (0 ∷ 1 ∷ [])) ≡ text (first ∷ []) (0 ∷ 1 ∷ [])
  accepted = refl

  refused : normalised (text (first ∷ last ∷ []) (3 ∷ 1 ∷ [])) ≡ text (first ∷ []) (0 ∷ 1 ∷ [])
  refused = refl
