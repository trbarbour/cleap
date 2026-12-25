{-# OPTIONS --safe --cubical-compatible #-}

-- After hiding, a condition can't mention a local bit: it is no variable of the caller.
-- expect: UnequalTerms
-- because: (⊤ ⊎ Var 0) !=< ⊥ of type Set
module CA19D.HiddenBit where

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

accepted : Maybe (Answer 3)
accepted = restrict (seen is true ∷ []) open₃

refused : Maybe (Answer 3)
refused = restrict (only₁ is true ∷ []) open₃
