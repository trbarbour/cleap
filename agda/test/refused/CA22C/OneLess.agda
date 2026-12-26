{-# OPTIONS --safe --cubical-compatible #-}

-- The criterion with q in place of q + 1. For q = 0 it takes a place with one failure left
-- for the end of the search. The status alone shows the difference, before any transition.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA22C.OneLess where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA20J.Checkpoint using (probe)
open import CA22C.Observing
open import CA22C.Controls using (from)

opaque
  unfolding more-is

  accepted : least 1 0 ≡ least 0 0
  accepted = refl

  refused : statuses (steps 0) (from 8) ≡ statuses (steps 0) (from 9)
  refused = refl
