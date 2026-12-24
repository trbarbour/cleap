{-# OPTIONS --safe --cubical-compatible --erasure #-}
-- Agda issue 6990, the step at fault: from an equation between two boxes whose content is erased, an equation between the
-- contents that isn't erased.
module ErasedMatch where

open import Agda.Primitive
open import Agda.Builtin.Equality

data Box {ℓ} (@0 A : Set ℓ) : Set ℓ where
  [_] : @0 A → Box A

unbox : ∀ {ℓ} {A : Set ℓ} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
unbox refl = refl
