{-# OPTIONS --safe --cubical-compatible #-}

-- A name that differs, and that is read, is said not to matter.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA27N.AlwaysShared where

open import Kics.Base
open import Kics.Runtime
open import CA27N.Again
open import CA27N.Controls
open import CA27N.Reads

accepted : pairs-with by-reading 9 9 ((k₁ , true) ∷ []) both-orders second (λ _ s → s) ≡ 1
accepted = refl

refused : pairs-with by-reading 9 9 ((k₁ , false) ∷ []) both-orders second (λ _ s → s) ≡ 1
refused = refl
