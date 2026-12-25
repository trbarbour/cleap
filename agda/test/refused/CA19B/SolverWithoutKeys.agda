{-# OPTIONS --safe --cubical-compatible #-}

-- The solver isn't told that the second draw has the key of the first.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA19B.SolverWithoutKeys where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Words
open import CA19B.Table
open import CA19B.Controls

accepted : by-store 1 [] ≡ solved 1 ((a , true) ∷ []) (b , tt) []
accepted = refl

refused : by-store 1 [] ≡ solved 1 ((a , true) ∷ []) (a , tt) []
refused = refl
