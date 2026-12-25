{-# OPTIONS --safe --cubical-compatible #-}

-- The two draws share one key, so the hypothesis of every theorem fails.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA14C.RepeatedKey where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract
open import CA14C.Controls

accepted : (f : Nat) → 2 ≤ f → search f [] (program 2 two [] row) ≡ outcome (models 2 []) exhausted
accepted = ordered 2 [] two two-distinct (refl , refl , tt) [] row

refused : (f : Nat) → 2 ≤ f → search f [] (program 2 twice [] row) ≡ outcome (models 2 []) exhausted
refused = ordered 2 [] twice ((refl , tt) , tt , tt) (refl , refl , tt) [] row
