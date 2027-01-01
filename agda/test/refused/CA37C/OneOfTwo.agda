{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: y isn't 0 with x at most 1. The answer about y alone is taken for enough, and the branch x = 0 stays.
-- expect: UnequalTerms
-- because: of type List
module CA37C.OneOfTwo where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA31A.Stock using (yes; no)
open import CA35C.Asked
open import CA37C.Controls
open import CA37C.Decide
open import CA37C.Rows

accepted : Does x≤1 2 second 0 (y-is-x ∷ x-is-1 ∷ [])
accepted = refl

refused : Does x≤1 2 second 0 (y-is-x ∷ [])
refused = refl
