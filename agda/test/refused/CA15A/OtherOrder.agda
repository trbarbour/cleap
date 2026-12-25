{-# OPTIONS --safe --cubical-compatible #-}

-- Bits numbered in another order give the same rows, and not the search's list.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA15A.OtherOrder where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Controls using (two)
open import CA15A.Solve
open import CA15A.Reorder
open import CA15A.Controls using (crossed)

accepted : search 2 [] (program 2 two [] λ β → β) ≡ outcome (by-store 2 []) exhausted
accepted = refl

refused : search 2 [] (program 2 two [] λ β → β) ≡ outcome (through crossed []) exhausted
refused = refl
