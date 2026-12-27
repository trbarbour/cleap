{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C: a certificate from an earlier decision to go on. Only a selected value hides.
-- expect: UnequalTerms
-- because: true != false
module CA28C.GoingOnHides where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA28C.Controls using (k₀; k₁)
open import CA28C.Hides
open import CA28C.Price

selected went-on : Decisions
selected = (k₀ , false) ∷ []
went-on  = (k₀ , true) ∷ []

accepted : Hides selected (ladder 2 k₀) k₀ k₁
accepted = inl (refl , refl , (inl tt , refl) , refl)

wrong : Hides went-on (ladder 2 k₀) k₀ k₁
wrong = inl (refl , refl , (inl tt , refl) , refl)
