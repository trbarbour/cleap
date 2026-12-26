{-# OPTIONS --safe --cubical-compatible #-}

-- Only the number of answers is kept, in place of the transitions. Two histories delivered one
-- answer each, and spent 3 and 6. Whoever keeps the same for both can't go on exactly.
-- expect: UnequalTerms
-- because: 3 != 6
module CA20J.CountOnly where

open import Kics.Base
open import CA11F.Machine using (length)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA19J.Controls using (hasty; patient)
open import CA20J.Checkpoint

opaque
  unfolding more-is

  accepted : length (fst (serve hasty (by-rounds 1 deep))) ≡ length (fst (serve patient (by-rounds 1 deep)))
  accepted = refl

  refused : checkpoint 1 deep hasty ≡ checkpoint 1 deep patient
  refused = refl
