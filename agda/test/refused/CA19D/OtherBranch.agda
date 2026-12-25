{-# OPTIONS --safe --cubical-compatible #-}

-- An alternative can't use the local bits of the other one: this one has a single local bit.
-- expect: UnequalTerms
-- because: (⊤ ⊎ Var 0) !=< ⊥ of type Set
module CA19D.OtherBranch where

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

accepted : Branch 3
accepted = branch 2 (first₂ ≐ skip 2 seen ∷ [])

refused : Branch 3
refused = branch 1 (first₂ ≐ skip 2 seen ∷ [])
