{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T: 0 is a miss, and not a reference to the first place.
-- expect: UnequalTerms
-- because: nothing != just at-0
module CA34T.MissIsNoPlace where

open import Kics.Base
open import CA34T.Controls using (from-fork ; with-references ; at-0)
open import CA34T.Once

opaque
  unfolding decode

  accepted : from-fork 5 (with-references 5 (1 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ [])
  accepted = refl

  refused : from-fork 5 (with-references 5 (1 ∷ 0 ∷ [])) ≡ inr (just at-0 ∷ [])
  refused = refl
