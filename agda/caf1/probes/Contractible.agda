{-# OPTIONS --safe --cubical #-}
-- For issue 8974. T is a type with one element up to a path, but `here` and `there` differ for the checker. A path between
-- them has to swap the Booleans on its way; `swaps` says so for every path.
module Contractible where

open import Prelude
open import Univalence using (swap)
open import Agda.Builtin.Cubical.Glue using (_≃_; equiv-proof)

T : Set₁
T = Σ Set λ X → X ≡ Bool

record ⊤₁ : Set₁ where
  constructor tt₁

here there : T
here  = Bool , refl
there = Bool , swap

toEnd : (t : T) → t ≡ here
toEnd (X , p) i = p i , λ j → p (i ∨ j)

private
  inverse : {A : Set₁} {x y : A} → x ≡ y → y ≡ x
  inverse p i = p (~ i)

one : T ≃ ⊤₁
one .fst _ = tt₁
one .snd .equiv-proof _ = (here , refl) , λ z i → toEnd (z .fst) (~ i) , refl

swaps : (p : here ≡ there) → true ≡ transport swap (transport (λ i → p i .fst) true)
swaps p i = transport (p i .snd) (transp (λ k → p (i ∧ k) .fst) (~ i) true)
