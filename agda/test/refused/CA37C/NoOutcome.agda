{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: two answers can't say it, and that is taken for "no rows".
-- expect: UnequalTerms
-- because: nothing != just
module CA37C.NoOutcome where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA31A.Stock using (yes; no)
open import CA35C.Asked
open import CA37C.Controls
open import CA37C.Decide
open import CA37C.Rows

accepted : ask-without [] x≤1 second 0 2 1 9 ≡ just (outcome [] exhausted)
accepted = refl

refused : ask-without [] [] second 1 2 1 9 ≡ just (outcome [] exhausted)
refused = refl
