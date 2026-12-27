{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K: checked rows say nothing about rows that are missing behind them.
-- expect: UnequalTerms
-- because: != [] of type List (Nat × Nat)
module CA28K.RowsAreEnough where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA13D.General using (answer)
open import CA25M.Updates using (skip)
open import CA28K.Check

accepted : (checks 0 4 4 2 5 0 ((4 , 0) ∷ []) ≡ true) × (skip 3 (answers (answer 0 4 4 2 5)) ≡ [])
accepted = refl , refl

wrong : skip 1 (answers (answer 0 4 4 2 5)) ≡ []
wrong = refl
