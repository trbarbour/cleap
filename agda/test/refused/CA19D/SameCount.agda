{-# OPTIONS --safe --cubical-compatible #-}

-- Removing the unknown of a free local bit changes how often a row is listed.
-- expect: UnequalTerms
-- because: 16 != 8 of type Nat
module CA19D.SameCount where

open import Kics.Base
open import CA13H.Language using (Var; Problem; _is_; _≐_)
open import CA15D.Answer using (Answer)
open import CA15D.Listed using (readout; readout?)
open import CA18C.Regions using (restrict)
open import CA19D.Spec
open import CA19D.Hide
open import CA19D.Counts using (left-open)
open import CA19D.Apart
open import CA19D.Controls

accepted : size (readout? (map? (hide 1) (extended follows₁ open₃))) ≡ size (readout? (map? (λ x → drops 1 (hide 1 x)) (extended follows₁ open₃)))
accepted = refl

refused : size (readout? (map? (hide 2) (extended follows₂ open₃))) ≡ size (readout? (map? (λ x → drops 2 (hide 2 x)) (extended follows₂ open₃)))
refused = refl
