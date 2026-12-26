{-# OPTIONS --safe --cubical-compatible #-}

-- The record is made without the caller's decision.
-- expect: UnequalTerms
-- because: 6 != 4 of type Nat
module CA22K.WithoutCaller where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA22K.Condition
open import CA22K.Controls
open import CA22K.Overhead
open import CA22K.Tests

accepted : size (answers (pairs 9 preset (bit p) right-tree)) ≡ 4
accepted = refl

refused : size (answers (pairs 9 [] (bit p) right-tree)) ≡ 4
refused = refl
