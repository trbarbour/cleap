{-# OPTIONS --safe --cubical-compatible #-}

-- The solver is taken to be called at each block that is reached. The price of one is too high here.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA20B.UnpaidSolve where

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

accepted : one-walk 1 [] early ≡ (1 , 2 , 1)
accepted = refl

refused : one-walk 1 [] early ≡ (1 , 2 , 2)
refused = refl
