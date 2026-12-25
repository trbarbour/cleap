{-# OPTIONS --safe --cubical-compatible #-}

-- One unit less fuel than there are draws.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA14C.ShortFuel where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract
open import CA14C.Controls

accepted : search 2 [] (program 2 two unequal row) ≡ outcome (models 2 unequal) exhausted
accepted = ordered 2 [] two two-distinct (refl , refl , tt) unequal row 2 tt

refused : search 1 [] (program 2 two unequal row) ≡ outcome (models 2 unequal) exhausted
refused = ordered 2 [] two two-distinct (refl , refl , tt) unequal row 1 tt
