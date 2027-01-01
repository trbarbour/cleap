{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: the guard is said to be at a wanted pair.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA37Q.WantedPair where

open import Kics.Base
open import CA31A.Stock using (no)
open import CA34A.Asked using (y-below-x)
open import CA35B.Language
open import CA35Q.Caller using (complete; incomplete)
open import CA36B.Guard using (when-decided)
open import CA37A.Select using (guard)
open import CA37Q.Caller
open import CA37Q.Controls using (by)
open import CA37Q.Wide

accepted : wide (y-differs 1 ∷ []) 2 ≡ guard 1 1 ((y-below-x 1 , no) ∷ [])
accepted = refl

refused : wide (y-differs 1 ∷ []) 2 ≡ guard 1 0 ((y-below-x 1 , no) ∷ [])
refused = refl
