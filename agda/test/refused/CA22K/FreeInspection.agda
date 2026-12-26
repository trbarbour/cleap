{-# OPTIONS --safe --cubical-compatible #-}

-- The keys that a test looks at are left out of its cost.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA22K.FreeInspection where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA22K.Condition
open import CA22K.Controls
open import CA22K.Overhead
open import CA22K.Tests

accepted : before unrelated (keys (bit p)) (keys (bit q)) ≡ 2
accepted = refl

refused : before unrelated (keys (bit p)) (keys (bit q)) ≡ 1
refused = refl
