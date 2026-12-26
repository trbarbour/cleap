{-# OPTIONS --safe --cubical-compatible #-}

-- The shared key is open, and the product is used without a test.
-- expect: UnequalTerms
-- because: 12 != 6 of type Nat
module CA22K.OpenKey where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA22K.Condition
open import CA22K.Controls
open import CA22K.Overhead
open import CA22K.Tests

accepted : size (answers (checked-pairs 9 [] left-tree right-tree)) ≡ 6
accepted = refl

refused : size (answers (pairs 9 [] left-tree right-tree)) ≡ 6
refused = refl
