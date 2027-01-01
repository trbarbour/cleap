{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: of two opposite answers to one question the later one is said to count.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA37C.LastCounts where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA31A.Stock using (yes; no)
open import CA35C.Asked
open import CA37C.Controls
open import CA37C.Decide
open import CA37C.Rows

accepted : rows (((second , 0) , no) ∷ ((second , 0) , yes) ∷ x≤1) 2 ≡ rows (((second , 0) , no) ∷ x≤1) 2
accepted = refl

refused : rows (((second , 0) , no) ∷ ((second , 0) , yes) ∷ x≤1) 2 ≡ rows (((second , 0) , yes) ∷ x≤1) 2
refused = refl
