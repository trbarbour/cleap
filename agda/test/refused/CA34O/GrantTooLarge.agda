{-# OPTIONS --safe --cubical-compatible #-}

-- A grant for more rows than there is a budget for, offered as one that isn't cut.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA34O.GrantTooLarge where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA33O.Adaptive using (none-ever ; insisting)
open import CA33O.Controls using (always-honest ; once)
open import CA34O.Budgeted
open import CA34O.Controls

asked-for : Nat → Set
asked-for R = grants (from (blind (insisting 1)) always-honest 5 0 (budget 1 R 1)) ≡ 2 ∷ []
  where
  grants : Begun → List Nat
  grants (begun x)     = realised x
  grants (not-begun _) = []

accepted : asked-for 2
accepted = refl

refused′ : asked-for 1
refused′ = refl
