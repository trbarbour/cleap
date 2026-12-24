{-# OPTIONS --safe --cubical-compatible #-}

-- 0 is a first field and 1 a second one, in runs of their own. No position of the shared program has them together.
-- expect: UnequalTerms
-- because: 0 != 1
module CA10F.PairFromTwoRuns where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload

accepted : (0 ∈ answers (result lazy-first 1 1)) × (1 ∈ answers (result lazy-second 1 2)) × ((0 , 1) ∈ answers (result independent 1 3))
accepted = inr (inl refl) , inl refl , inr (inr (inr (inl refl)))

refused : (0 , 1) ∈ answers (result full 1 2)
refused = inr (inr (inl refl))
