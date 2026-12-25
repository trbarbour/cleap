{-# OPTIONS --safe --cubical-compatible #-}

-- The solver refutes the guards at once. The search still needs a unit for its draw, and is cut without it.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA19A.ContradictionIsFree where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19A.Client
open import CA19A.Controls

accepted : search 1 [] (program 2 twice differ whole) ≡ outcome (solved 2 [] twice differ) exhausted
accepted = refl

refused : search 0 [] (program 2 twice differ whole) ≡ outcome (solved 2 [] twice differ) exhausted
refused = refl
