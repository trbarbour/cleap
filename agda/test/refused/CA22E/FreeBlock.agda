{-# OPTIONS --safe --cubical-compatible #-}

-- Only the row that is read is charged, though the solver makes 64.
-- expect: UnequalTerms
-- because: 64 != 1 of type Nat
module CA22E.FreeBlock where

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

accepted : costs 1 6 (wide 6 []) ≡ cost 0 1 1 64 1
accepted = refl

refused : costs 1 6 (wide 6 []) ≡ cost 0 1 1 1 1
refused = refl
