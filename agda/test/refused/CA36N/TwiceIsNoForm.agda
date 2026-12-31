{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36N: a place that stands twice is found by the index too.
-- expect: UnequalTerms
-- because: inl other-form !=
module CA36N.TwiceIsNoForm where

open import Kics.Base
open import CA32I.Controls using (fork)
open import CA34T.Controls using (all-answers ; at-0)
open import CA34T.Once
open import CA35T.Canonical using (other-form) renaming (refused to refused-by)
open import CA35T.Controls using (text ; first ; last)
open import CA36N.OnePass

opaque
  unfolding encode decode

  accepted : strictly-once indexed fork 5 [] (all-answers 5) (text (first ∷ []) (1 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ just at-0 ∷ [])
  accepted = refl

  refused : strictly-once indexed fork 5 [] (all-answers 5) (text (first ∷ first ∷ []) (1 ∷ 2 ∷ [])) ≡ inr (just at-0 ∷ just at-0 ∷ [])
  refused = refl
