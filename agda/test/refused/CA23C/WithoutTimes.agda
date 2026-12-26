{-# OPTIONS --safe --cubical-compatible #-}

-- The answers of the next transitions without their times. They are the same for these two
-- places, and one of them gives its answer a transition earlier.
-- expect: UnequalTerms
-- because: [] != 2 ∷ []
module CA23C.WithoutTimes where

open import Kics.Base
open import CA11J.RoundsCertified using (more-is)
open import CA23C.Trace
open import CA23C.Controls using (from; untimed)

opaque
  unfolding more-is

  accepted : untimed (trace 3 (from 0)) ≡ untimed (trace 3 (from 1))
  accepted = refl

  refused : replies (steps 2) (from 0) ≡ replies (steps 2) (from 1)
  refused = refl
