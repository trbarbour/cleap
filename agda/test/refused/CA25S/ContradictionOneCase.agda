{-# OPTIONS --safe --cubical-compatible #-}

-- Without clauses there is one case, and with contradicting conditions none.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA25S.ContradictionOneCase where

open import Kics.Base
open import CA23I.Controls using (one-bit)
open import CA25S.Controls

accepted : fst (case-numbers equal (one-bit [])) ≡ 1
accepted = refl

refused : fst (case-numbers impossible (one-bit [])) ≡ 1
refused = refl
