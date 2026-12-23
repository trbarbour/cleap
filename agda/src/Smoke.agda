{-# OPTIONS --safe --cubical --guardedness #-}

-- The smoke test of step CA0: the pinned Agda checks a file against the pinned Cubical library, and univalence computes.
module Smoke where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Bool using (Bool; true; false; notEquiv)

flip : Bool ≡ Bool
flip = ua notEquiv

_ : transport flip true ≡ false
_ = refl
