-- Issue #6990: the match of Issue6990.agda under --without-K, which
-- should accept only what --cubical-compatible can accept, too.
-- Before the fix there was not even a warning.

{-# OPTIONS --safe --without-K --erasure #-}

module Issue6990-without-K where

open import Agda.Builtin.Equality

data Box (@0 A : Set₁) : Set₁ where
  [_] : @0 A → Box A

bad : {A : Set₁} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
bad refl = refl
