{-# OPTIONS --safe --cubical-compatible #-}

-- One request for all that is allowed, in place of one transition at a time. It shows the
-- same for the places with 2 and with 1 left, and the other list doesn't.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA22C.OneRequest where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA20J.Checkpoint using (probe)
open import CA22C.Observing
open import CA22C.Controls using (from)

opaque
  unfolding more-is

  accepted : statuses (probe 2) (from 7) ≡ statuses (probe 2) (from 8)
  accepted = refl

  refused : statuses (steps 2) (from 7) ≡ statuses (steps 2) (from 8)
  refused = refl
