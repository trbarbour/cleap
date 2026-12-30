{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T: CA34T's reader takes a text in which a place stands twice, but the strict reader doesn't.
-- expect: UnequalTerms
-- because: other-form !=
module CA35T.TwiceIsNotTaken where

open import Kics.Base
open import CA34T.Controls using (at-0 ; at-1 ; all-answers)
open import CA32I.Controls using (fork)
open import CA34T.Once
open import CA35T.Canonical using (normalised ; strictly)
open import CA35T.Controls using (text ; first ; last)

opaque
  unfolding encode decode

  accepted : seen fork 5 [] (all-answers 5) (text (first ∷ first ∷ []) (1 ∷ 2 ∷ [])) ≡ inr (just at-0 ∷ just at-0 ∷ [])
  accepted = refl

  refused : strictly fork 5 [] (all-answers 5) (text (first ∷ first ∷ []) (1 ∷ 2 ∷ [])) ≡ inr (just at-0 ∷ just at-0 ∷ [])
  refused = refl
