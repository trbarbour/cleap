{-# OPTIONS --safe --cubical-compatible #-}

-- A decision on another key is taken for one on the shared key.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA22K.UnrelatedDecision where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA22K.Condition
open import CA22K.Controls
open import CA22K.Overhead
open import CA22K.Tests

accepted : settled preset left-tree right-tree ≡ true
accepted = refl

refused : settled unrelated left-tree right-tree ≡ true
refused = refl
