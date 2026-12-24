{-# OPTIONS --safe --cubical #-}
-- Agda issue 8974 at a Glue type. The contradiction is ours; the first step is upstream's test Issue8974Glue.
module I8974Glue where

open import Prelude
open import Univalence using (swap)
open import Contractible
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue)

G : I → Set₁
G i = primGlue ⊤₁ {φ = i} (λ _ → T) (λ _ → one)

-- Both ends have the base tt₁, and on i = i1 they are `here` and `there`. The constant path was accepted.
constant : (i : I) → PathP (λ _ → G i) (prim^glue {φ = i} (λ _ → here) tt₁) (prim^glue {φ = i} (λ _ → there) tt₁)
constant i _ = prim^glue {φ = i} (λ _ → here) tt₁

-- So at i = i1 there is a path that computes as if it moved nothing.
true≡false : true ≡ false
true≡false = swaps (constant i1)

impossible : Empty
impossible = transport (λ i → distinguish (true≡false i)) tt
  where distinguish : Bool → Set
        distinguish true  = ⊤
        distinguish false = Empty
