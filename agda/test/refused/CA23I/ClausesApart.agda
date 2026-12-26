{-# OPTIONS --safe --cubical-compatible #-}

-- Clauses counted as if each had its own private bit. Where a common literal holds, nothing is seen.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA23I.ClausesApart where

open import Kics.Base
open import CA23I.Cases
open import CA23I.Controls

accepted : separately x-or-y z-or-not-y (xz-are true false) ≡ at-fuel 1 (xz-are true false) (chosen shared)
accepted = refl

refused : separately x-or-y z-or-not-y (xz-are false false) ≡ at-fuel 1 (xz-are false false) (chosen shared)
refused = refl
