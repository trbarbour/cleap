{-# OPTIONS --safe --cubical-compatible --erasure #-}
-- Issue 6990, a second form, from the discussion there: the index of the equation is erased. In the modes that Cubical
-- modules can import this is refused already, and `--without-K` alone accepts it.
module ErasedIndex where

open import Agda.Primitive
open import Agda.Builtin.Equality

data Same {ℓ} {A : Set ℓ} (@0 x : A) : @0 A → Set ℓ where
  same : Same x x

unbox : ∀ {ℓ} {A : Set ℓ} {x y : A} → Same x y → x ≡ y
unbox same = refl
