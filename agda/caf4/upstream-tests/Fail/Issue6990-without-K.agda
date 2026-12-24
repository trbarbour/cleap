-- Issue #6990: a match may not use the injectivity of a constructor
-- in an erased argument, unless its result is erased, too.
-- With erased univalence, `bad` gives a Boolean that is provably
-- false, but compiled to true.

{-# OPTIONS --safe --without-K --erasure #-}

module Issue6990-without-K where

open import Agda.Builtin.Equality

data Box (@0 A : Set₁) : Set₁ where
  [_] : @0 A → Box A

bad : {A : Set₁} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
bad refl = refl
