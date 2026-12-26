{-# OPTIONS --safe --cubical-compatible #-}

-- A request that has its answer early hasn't used its whole quota, with this store either.
-- expect: UnequalTerms
-- because: 3 != 100
module CA21A.WholeQuota where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA12A.Controls using (deep)
open import CA21A.Counting

opaque
  unfolding more-countedᶜ

  accepted : transitions-in (more-countedᶜ (1 answers-within 100) (by-rounds-in compressed 1 deep)) ≡ 3
  accepted = refl

  refused : transitions-in (more-countedᶜ (1 answers-within 100) (by-rounds-in compressed 1 deep)) ≡ 100
  refused = refl
