{-# OPTIONS --safe --cubical-compatible #-}

-- A condition on visible bits has to be moved past the local ones, however many there are.
-- expect: UnequalTerms
-- because: j != (m + j) of type Nat
module CA19D.NotMoved where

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

accepted : (m : Nat) {j : Nat} → Problem j → Answer (m + j) → Maybe (Answer (m + j))
accepted m cs a = restrict (lifted m cs) a

refused : (m : Nat) {j : Nat} → Problem j → Answer (m + j) → Maybe (Answer (m + j))
refused m cs a = restrict cs a
