{-# OPTIONS --safe --cubical #-}
-- Agda issue 8974 at a composition in the universe. The first step is upstream's test Issue8974HCompU.
module I8974HComp where

open import Prelude
open import Univalence using (swap; idEquiv)
open import Contractible
open import Agda.Builtin.Cubical.Glue using (primGlue)
open import Agda.Builtin.Cubical.Sub using (inS)
open import Agda.Builtin.Cubical.HCompU using (prim^glueU)

L : I → Set₁
L j = primGlue ⊤₁ {φ = j ∨ ~ j} (λ { (j = i0) → ⊤₁ ; (j = i1) → T }) (λ { (j = i0) → idEquiv ⊤₁ ; (j = i1) → one })

H : I → Set₁
H i = hcomp {φ = i} (λ j _ → L j) ⊤₁

constant : (i : I) → PathP (λ _ → H i)
  (prim^glueU {φ = i} {T = λ j _ → L j} {A = inS ⊤₁} (λ _ → here) tt₁)
  (prim^glueU {φ = i} {T = λ j _ → L j} {A = inS ⊤₁} (λ _ → there) tt₁)
constant i = refl

true≡false : true ≡ false
true≡false = swaps (constant i1)

impossible : Empty
impossible = transport (λ i → distinguish (true≡false i)) tt
  where distinguish : Bool → Set
        distinguish true  = ⊤
        distinguish false = Empty
