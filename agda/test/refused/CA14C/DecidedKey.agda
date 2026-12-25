{-# OPTIONS --safe --cubical-compatible #-}

-- The key `a` was decided before the program began.
-- expect: UnequalTerms
-- because: just false != nothing of type Maybe Bool
module CA14C.DecidedKey where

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

refused : (f : Nat) → 2 ≤ f → search f earlier (program 2 two [] row) ≡ outcome (models 2 []) exhausted
refused = ordered 2 earlier two two-distinct (refl , refl , tt) [] row
