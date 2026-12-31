{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36N: a fault of the form doesn't end the pass. A reference to no place behind it is what is refused.
-- expect: UnequalTerms
-- because: != other-form
module CA36N.NowhereComesFirst where

open import Kics.Base
open import CA32I.Controls using (fork)
open import CA34T.Controls using (all-answers ; at-0)
open import CA34T.Once
open import CA35T.Canonical using (other-form) renaming (refused to refused-by)
open import CA35T.Controls using (text ; first ; last)
open import CA36N.OnePass

opaque
  unfolding encode decode

  accepted : strictly-once indexed fork 5 [] (all-answers 5) (text (first ∷ last ∷ []) (2 ∷ 1 ∷ [])) ≡ inl other-form
  accepted = refl

  refused : strictly-once indexed fork 5 [] (all-answers 5) (text (first ∷ last ∷ []) (2 ∷ 3 ∷ [])) ≡ inl other-form
  refused = refl
