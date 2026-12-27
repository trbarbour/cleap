{-# OPTIONS --safe --cubical-compatible #-}

-- A decided key is told at its first position only. That is enough where no key comes again.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA27D.ToldOnce where

open import Kics.Base
open import CA18D.Word using (length)
open import CA20C.Controls using (x ; y ; z)
open import CA27D.Controls
open import CA27D.Index

accepted : length (indexed 3 δ₁ (x , y , z , tt)) ≡ length told-once
accepted = refl

refused : length (indexed 3 δ₁ (x , y , x , tt)) ≡ length told-once
refused = refl
