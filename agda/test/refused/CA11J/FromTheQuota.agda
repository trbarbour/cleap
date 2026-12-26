{-# OPTIONS --safe --cubical-compatible #-}

-- A client that saves the quota of its request, 100, and not the 3 transitions that it made.
-- `deep` has one more answer after them.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA11J.FromTheQuota where

open import Kics.Base
open import Kics.Runtime using (Status; exhausted; cut)
open import CA11J.RoundsStores using (list; by-rounds-in; state-in)
open import CA11J.RoundsCounted
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)

opaque
  unfolding more-counted from-list resume-at

  accepted : state-in list (resume-at list 1 deep 3) ≡ cut
  accepted = refl

  refused : state-in list (resume-at list 1 deep 100) ≡ cut
  refused = refl
