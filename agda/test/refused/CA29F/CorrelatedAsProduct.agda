{-# OPTIONS --safe --cubical-compatible #-}

-- A weight that is 1 if two names are equal and else 0. Pairs that are right for the two equal rows are wrong for the others.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA29F.CorrelatedAsProduct where

open import Kics.Base
open import CA13H.Store using (start)
open import CA29F.Controls
open import CA29F.Exact using (ones ; two-bits)
open import CA29F.Weights using (row-weight)

accepted : row-weight 2 (start 2) (ones 2 (start 2)) (two-bits true true) ≡ if-equal true true
accepted = refl

refused : row-weight 2 (start 2) (ones 2 (start 2)) (two-bits true false) ≡ if-equal true false
refused = refl
