{-# OPTIONS --safe --cubical-compatible #-}

-- A split on a key that a split above has decided costs no unit.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA28F.DecidedCharged where

open import Kics.Base

open import CA28F.Inspect
open import CA28F.Controls

accepted : to-open [] twice ≡ 1
accepted = refl

refused : to-open [] twice ≡ 2
refused = refl
