-- Issue #6990: neighbours of the match in test/Fail/Issue6990.agda
-- that should remain accepted.

{-# OPTIONS --safe --cubical-compatible --erasure #-}

module Issue6990 where

open import Agda.Builtin.Equality

data Box (@0 A : Set₁) : Set₁ where
  [_] : @0 A → Box A

-- The result is erased.

@0 erased-result : {A : Set₁} {x y : A} → [ x ] ≡ [ y ] → x ≡ y
erased-result refl = refl

-- The argument of the constructor is not erased.

data Full (A : Set₁) : Set₁ where
  full : A → Full A

unfull : {A : Set₁} {x y : A} → full x ≡ full y → x ≡ y
unfull refl = refl
