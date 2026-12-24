{-# OPTIONS --safe --cubical #-}
-- Control for issue 9031: the same relation between a small type and a larger base, with the small one lifted first.
module LiftedGlue where

open import Prelude
open import Univalence using (equivalence)
open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_)

record Lift (A : Set) : Set₁ where
  constructor lift
  field lower : A
open Lift

record ⊤₁ : Set₁ where
  constructor tt₁

glued : I → Set₁
glued i = primGlue ⊤₁ {φ = i} (λ _ → Lift ⊤) (λ _ → equivalence (λ _ → tt₁) (λ _ → lift tt) (λ _ → refl) (λ _ → refl))
