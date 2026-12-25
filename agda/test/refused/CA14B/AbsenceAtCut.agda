{-# OPTIONS --safe --cubical-compatible #-}

-- The run is complete, but its search was cut: 1 has a derivation and isn't in the list. Absence needs the status exhausted.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA14B.AbsenceAtCut where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import Kics.Runtime
open import CA14B.Policy
open import CA14B.Loop
open import CA14B.Correct
open import CA14B.Controls

accepted : {v : Nat} → v ∈ given (consume (steady 0) 2 [] deep) ≅ Derivation [] deep v
accepted = at-exhaustion (steady 0) 2 [] deep refl

refused : {v : Nat} → v ∈ given (consume (steady 0) 1 [] deep) ≅ Derivation [] deep v
refused = at-exhaustion (steady 0) 1 [] deep refl
