{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L: the same keys, but each at the place where it comes first. Then the solver's
-- unknowns have other numbers. In this list the first unknown is `q` and not `p`.
-- expect: UnequalTerms
-- because: false != true
module CA21L.FirstPlace where

open import Kics.Base
open import Kics.Runtime using (ID)
open import CA18B.Hints using (key)
open import CA19F.Program using (distinct)
open import CA21L.Distinct
open import CA21L.Controls using (p; q; r; at-first-places)

accepted : key (distinct-indexed (p ∷ q ∷ r ∷ p ∷ [])) (inl tt) ≡ q
accepted = refl

wrong : key (at-first-places (p ∷ q ∷ r ∷ p ∷ [])) (inl tt) ≡ q
wrong = refl
