{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: the solver runs out of fuel too, and its reply is said to have all rows.
-- expect: UnequalTerms
-- because: complete ((4 , 0) ∷ []) of type CA35Q.Caller.Reply
module CA37Q.CutIsComplete where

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

accepted : by (solving when-decided) ≡ incomplete ((4 , 0) ∷ [])
accepted = refl

refused : by (solving when-decided) ≡ complete ((4 , 0) ∷ [])
refused = refl
