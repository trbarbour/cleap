{-# OPTIONS --safe --cubical-compatible #-}

-- The walk is taken to look once for each branch that stopped.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA20B.StopPerBranch where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Project using (size)
open import CA19A.Compile using (added)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA19B.Words using (stopped)
open import CA20B.Shared
open import CA20B.Plans
open import CA20B.Controls

accepted : one-walk 0 [] two-open ≡ (1 , 0 , 0)
accepted = refl

refused : one-walk 0 [] two-open ≡ (size (stopped 0 [] two-open) , 0 , 0)
refused = refl
