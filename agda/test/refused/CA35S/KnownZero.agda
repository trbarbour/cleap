{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S: a group with a pair that is known to be empty is passed, and none of its triples is asked.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA35S.KnownZero where

open import Kics.Base
open import CA35S.Controls
open import CA33D.Controls using (known-with ; planes)

accepted : fst (at-the-group (known-with planes [])) ≡ 0 ∷ 3 ∷ 5 ∷ []
accepted = refl

refused : fst (at-the-group (known-with planes [])) ≡ 1 ∷ 3 ∷ 5 ∷ []
refused = refl
