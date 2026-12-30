{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T: row 1 is asked for twice, and its place is in the text once. A third place for the repeat isn't there, so
-- the reference to it is refused with the whole text.
-- expect: UnequalTerms
-- because: inl (dangling 2) != inr
module CA34T.RepeatHasNoPlaceOfItsOwn where

open import Kics.Base
open import CA34T.Controls using (from-fork ; with-references ; at-0 ; at-1)
open import CA34T.Once

opaque
  unfolding decode

  accepted : from-fork 5 (with-references 5 (3 ∷ 1 ∷ 2 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ just at-1 ∷ just at-0 ∷ [])
  accepted = refl

  refused : from-fork 5 (with-references 5 (3 ∷ 1 ∷ 2 ∷ 3 ∷ [])) ≡ inr (just at-0 ∷ just at-1 ∷ just at-0 ∷ [])
  refused = refl
