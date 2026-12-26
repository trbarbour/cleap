{-# OPTIONS --safe --cubical-compatible #-}

-- The page has room left, and the cut isn't told.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA22E.HiddenCut where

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

accepted : first-of 2 2 then-cut ≡ page (7 ∷ 0 ∷ []) filled
accepted = refl

refused : first-of 2 1 then-cut ≡ page (7 ∷ []) (ended 0 exhausted)
refused = refl
