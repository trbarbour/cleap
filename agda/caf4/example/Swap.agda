{-# OPTIONS --safe --erased-cubical --erasure #-}

-- An erased path from Bool to Bool that swaps its elements, by Agda's builtin Glue. Nothing is assumed.

module Swap where

open import Agda.Primitive.Cubical
  renaming (primIMin to infixr 20 _∧_; primIMax to infixr 20 _∨_; primINeg to infix 30 ~_; primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_; equiv-proof)
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma

not : Bool → Bool
not true  = false
not false = true

@0 not-not : ∀ b → Path (not (not b)) b
not-not true  _ = true
not-not false _ = false

@0 notEquiv : Bool ≃ Bool
notEquiv .fst = not
notEquiv .snd .equiv-proof y .fst = not y , not-not y
notEquiv .snd .equiv-proof y .snd (x , p) =
  transp (λ k → Path {A = Σ Bool λ z → Path (not z) (p k)} (not (p k) , not-not (p k)) (x , λ j → p (k ∧ j))) i0 (at-not x)
  where
  at-not : ∀ x → Path {A = Σ Bool λ z → Path (not z) (not x)} (not (not x) , not-not (not x)) (x , λ _ → not x)
  at-not true  _ = true , λ _ → false
  at-not false _ = false , λ _ → true

@0 idEquiv : Bool ≃ Bool
idEquiv .fst b = b
idEquiv .snd .equiv-proof y .fst = y , λ _ → y
idEquiv .snd .equiv-proof y .snd (x , p) i = p (~ i) , λ j → p (~ i ∨ j)

@0 swap : Path Bool Bool
swap i = primGlue Bool {φ = i ∨ ~ i} (λ _ → Bool) λ { (i = i0) → notEquiv ; (i = i1) → idEquiv }

-- A Boolean together with an erased proof that it is false.
record False : Set where
  field
    value    : Bool
    @0 proof : Path value false
