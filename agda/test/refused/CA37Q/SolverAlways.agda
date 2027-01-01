{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: z has few values, and the solver is said to be chosen.
-- expect: UnequalTerms
-- because: of type Strategy
module CA37Q.SolverAlways where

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

accepted : chosen 16 ≡ solving when-decided
accepted = refl

refused : chosen 15 ≡ solving when-decided
refused = refl
