{-# OPTIONS --safe --cubical-compatible #-}

-- The fuel isn't charged for a split, and the cut is lost.
-- expect: UnequalTerms
-- because: exhausted != cut of type Status
module CA20B.FreeSplit where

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

accepted : status (one-pass 1 [] early) ≡ status (from-store 1 [] early)
accepted = refl

refused : status (unpaid-walk 1 [] early) ≡ status (from-store 1 [] early)
refused = refl
