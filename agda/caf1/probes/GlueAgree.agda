{-# OPTIONS --safe --cubical #-}
-- Control for issue 8974: two terms of one Glue type that agree on the face and in the base. The checker needs η to see
-- that they are equal.
module GlueAgree where

open import Prelude
open import Contractible
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; prim^unglue)

G : I → Set₁
G i = primGlue ⊤₁ {φ = i} (λ _ → T) (λ _ → one)

eta : (i : I) (g : G i) → g ≡ prim^glue {φ = i} (λ { (i = i1) → g }) (prim^unglue {φ = i} {T = λ _ → T} {e = λ _ → one} g)
eta i g _ = g
