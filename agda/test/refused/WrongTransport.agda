{-# OPTIONS --safe --cubical --guardedness #-}

-- expect: UnequalTerms
module WrongTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Bool using (Bool; true; notEquiv)

_ : transport (ua notEquiv) true ≡ true
_ = refl
