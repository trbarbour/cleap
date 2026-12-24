{-# OPTIONS --safe --cubical-compatible #-}

-- The deepest path is a witness against budget 1, and not against 2.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12B.MissedAtEnough where

open import Kics.Base
open import CA12B.Greatest
open import CA12B.Diagnosis
open import CA12B.Controls using (beside)

accepted : Missed 1 [] beside
accepted = deepest [] beside , tt

refused : Missed 2 [] beside
refused = deepest [] beside , tt
