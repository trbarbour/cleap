{-# OPTIONS --safe --cubical-compatible #-}

-- A solver that keeps the occurrences and not the order gives no outcome.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA14C.WrongOrder where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract
open import CA14C.Controls

accepted : size (map row (reversed 1 [])) ≡ size (answers (search 1 [] (program 1 (a , tt) [] row)))
accepted = same-number reversed 1 [] (a , tt) (tt , tt) (refl , tt) [] 1 tt row reversed-exact

refused : search 1 [] (program 1 (a , tt) [] row) ≡ outcome (map row (reversed 1 [])) exhausted
refused = refl
