{-# OPTIONS --safe --cubical-compatible #-}

-- Queries with the print of another tree.
-- expect: UnequalTerms
-- because: 1 !=< 11 of type Nat
module Saved.OtherPrint where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import CA12A.Controls using (deep)
open import Saved.Opening hiding (refused)
open import Saved.Print
open import Saved.Controls using (plus-ten)

numbers : ⊤ → List Nat
numbers _ = []
query : List Nat → Maybe ⊤
query [] = just tt
query _  = nothing
one other : ⊤ → Tree Nat
one _   = deep
other _ = plus-ten deep

its-print : Print numbers one
its-print = print-it

accepted : Queries
accepted = record { Query = ⊤ ; Answer = Nat ; numbers = numbers ; query = query ; back = λ _ → refl ; tree = one ; print = its-print }

refused : Queries
refused = record { Query = ⊤ ; Answer = Nat ; numbers = numbers ; query = query ; back = λ _ → refl ; tree = other ; print = its-print }
