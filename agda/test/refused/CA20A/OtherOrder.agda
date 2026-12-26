{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20A: the payments come in the order of the query's search, most coins of one
-- first. The same payments the other way round are not its outcome.
-- expect: UnequalTerms
-- because: 0 != 2
module CA20A.OtherOrder where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA19G.Tools using (as-outcome)
open import CA20A.Client using (fast)

accepted : outcome ((2 , 0) ∷ (0 , 1) ∷ []) exhausted ≡ as-outcome (fast 2 2 1 99 3)
accepted = refl

wrong : outcome ((0 , 1) ∷ (2 , 0) ∷ []) exhausted ≡ as-outcome (fast 2 2 1 99 3)
wrong = refl
