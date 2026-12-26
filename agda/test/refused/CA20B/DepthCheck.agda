{-# OPTIONS --safe --cubical-compatible #-}

-- The price of the longest way is asked for in advance, and the early answer is lost.
-- expect: UnequalTerms
-- because: [] !=
module CA20B.DepthCheck where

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

accepted : answers (one-pass 1 [] early) ≡ answers (from-store 1 [] early)
accepted = refl

refused : answers (depth-first-paid 1 [] early) ≡ answers (from-store 1 [] early)
refused = refl
