{-# OPTIONS --safe --cubical-compatible #-}

-- Two clauses don't have two cases together, as one clause has.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA23I.TwoCasesEach where

open import Kics.Base
open import CA23I.Cases
open import CA23I.Controls
open import CA15C.Finite using (size)
open import CA19D.Spec using (branch)

accepted : size (cases (branch 1 []) (x-or-y ∷ [])) ≡ 2
accepted = refl

refused : size (cases (branch 1 []) (x-or-y ∷ z-or-not-y ∷ [])) ≡ 2
refused = refl
