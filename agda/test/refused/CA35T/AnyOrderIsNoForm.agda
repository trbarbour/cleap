{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T: the order of the places is part of the form. With each place once and all needed a text can still not have it.
-- expect: UnequalTerms
-- because: d0 !=
module CA35T.AnyOrderIsNoForm where

open import Kics.Base
open import CA34T.Controls using (at-0 ; at-1 ; all-answers)
open import CA32I.Controls using (fork)
open import CA34T.Once
open import CA35T.Canonical using (normalised ; strictly)
open import CA35T.Controls using (text ; first ; last)

opaque
  unfolding encode decode

  accepted : normalised (text (last ∷ first ∷ []) (1 ∷ 2 ∷ [])) ≡ text (last ∷ first ∷ []) (1 ∷ 2 ∷ [])
  accepted = refl

  refused : normalised (text (last ∷ first ∷ []) (2 ∷ 1 ∷ [])) ≡ text (last ∷ first ∷ []) (2 ∷ 1 ∷ [])
  refused = refl
