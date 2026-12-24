{-# OPTIONS --safe --cubical-compatible #-}

-- The projections of a pair with a hidden cache determine its two fields, and not the pair.
-- expect: UnequalTerms
-- because: c != true
module CA9A.CachedUnique where

open import Kics.Base
open import CA9A.Products

accepted : {A B : Set} (x : Cached A B) {a : A} {b : B} → cached₁ x ≡ a → cached₂ x ≡ b → drop x ≡ entry a b
accepted (cached c a b) refl refl = refl

refused : {A B : Set} (x : Cached A B) {a : A} {b : B} → cached₁ x ≡ a → cached₂ x ≡ b → x ≡ cached true a b
refused (cached c a b) refl refl = refl
