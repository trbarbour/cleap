{-# OPTIONS --safe --cubical-compatible #-}

-- The solver finds no model, and the search is still cut.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA15A.ShortFuel where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Controls using (two; contradiction)
open import CA15A.Solve

accepted : search 2 [] (program 2 two contradiction λ β → β) ≡ outcome (by-store 2 contradiction) exhausted
accepted = refl

refused : search 1 [] (program 2 two contradiction λ β → β) ≡ outcome (by-store 2 contradiction) exhausted
refused = refl
