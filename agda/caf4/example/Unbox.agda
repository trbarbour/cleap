{-# OPTIONS --safe --cubical-compatible --erasure #-}

-- The definition that https://github.com/agda/agda/issues/6990 says should be rejected (there it is called `bad`).

module Unbox where

open import Agda.Builtin.Equality

data Box (@0 A : Set₁) : Set₁ where
  [_] : @0 A → Box A

unbox : {A : Set₁} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
unbox refl = refl
