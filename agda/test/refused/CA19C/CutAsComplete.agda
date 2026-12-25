{-# OPTIONS --safe --cubical-compatible #-}

-- A list with an answer from the right doesn't say that the left is done.
-- expect: UnequalTerms
-- because: cut != exhausted of type
module CA19C.CutAsComplete where

open import Kics.Base
open import Kics.Runtime using (status; cut; exhausted)
open import CA18C.Controls
open import CA19C.Noted
open import CA19C.Controls

accepted : status (runs 1 cut-left) ≡ cut
accepted = refl

refused : status (runs 1 cut-left) ≡ exhausted
refused = refl
