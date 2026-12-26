{-# OPTIONS --safe --cubical-compatible #-}

-- The solver's order is `false` first.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA22E.OtherOrder where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19B.Plan
open import CA20B.Plans
open import CA20B.Shared
open import CA22E.Plans
open import CA22E.Prefix
open import CA22E.Work
open import CA22E.Controls

accepted : first-of 1 1 (one-bit a) ≡ page (0 ∷ []) filled
accepted = refl

refused : first-of 1 1 (one-bit a) ≡ page (1 ∷ []) filled
refused = refl
