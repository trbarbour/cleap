{-# OPTIONS --safe --cubical-compatible #-}

-- A request that has its answer early hasn't used its whole quota.
-- expect: UnequalTerms
-- because: 3 != 100
module CA20I.WholeQuota where

open import Kics.Base
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA20I.Counting

opaque
  unfolding more-counted

  accepted : transitions (more-counted (1 answers-within 100) (by-rounds 1 deep)) ≡ 3
  accepted = refl

  refused : transitions (more-counted (1 answers-within 100) (by-rounds 1 deep)) ≡ 100
  refused = refl
