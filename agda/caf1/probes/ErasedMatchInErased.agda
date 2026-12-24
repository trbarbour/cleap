{-# OPTIONS --safe --cubical-compatible --erasure #-}
-- Control for issue 6990: the same match, where the result is erased too.
module ErasedMatchInErased where

open import Agda.Primitive
open import Agda.Builtin.Equality

data Box {ℓ} (@0 A : Set ℓ) : Set ℓ where
  [_] : @0 A → Box A

@0 unbox : ∀ {ℓ} {A : Set ℓ} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
unbox refl = refl
