{-# OPTIONS --safe --cubical-compatible #-}

-- A place of the search without decisions, for the same plan with a decision.
-- expect: UnequalTerms
-- because: [] !=< (two , true) ∷ [] of type
module CA31I.OtherDecisions where

open import Kics.Base
open import CA29C.Controls using (two)
open import CA31I.Controls
open import CA31I.Place

accepted : Place 5 [] fork
accepted = left-place

refused : Place 5 ((two , true) ∷ []) fork
refused = left-place
