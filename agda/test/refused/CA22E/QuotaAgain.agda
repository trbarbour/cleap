{-# OPTIONS --safe --cubical-compatible #-}

-- The right side gets the whole quota again.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA22E.QuotaAgain where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA19B.Plan
open import CA20B.Plans
open import CA20B.Shared
open import CA22E.Plans
open import CA22E.Prefix
open import CA22E.Work
open import CA22E.Controls

accepted : size (front (Wrong.wrong rest-only as-it-is filled 2 9 then-cut)) ≡ 2
accepted = refl

refused : size (front (Wrong.wrong whole-again as-it-is filled 2 9 then-cut)) ≡ 2
refused = refl
