{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: x is 2, and no y is left. Any of the three exclusions works as the guard. A later one is
-- said to be selected.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA37A.LaterFirst where

open import Kics.Base
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is; y-below-x)
open import CA35B.Language
open import CA37A.Select

no-y : Request
no-y = x-equals 2 ∷ not-both 2 1 ∷ not-both 2 2 ∷ not-both 2 0 ∷ []

accepted : quick no-y 2 ≡ guard 2 1 ((x-is 1 , no) ∷ (x-is 2 , yes) ∷ (y-below-x 1 , yes) ∷ (y-below-x 0 , no) ∷ [])
accepted = refl

refused : quick no-y 2 ≡ guard 2 2 ((x-is 1 , no) ∷ (x-is 2 , yes) ∷ (y-below-x 1 , no) ∷ (y-below-x 0 , yes) ∷ [])
refused = refl
