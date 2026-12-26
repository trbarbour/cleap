{-# OPTIONS --safe --cubical-compatible #-}

-- The quotas added up, in place of the transitions spent. The request stopped at its answer,
-- after 3 of the 4 transitions that it was allowed.
-- expect: UnequalTerms
-- because: != [] of type List (CA11F.Machine.Item Nat)
module CA20J.Quotas where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA19J.Runs using (spent; quotas)
open import CA20J.Checkpoint

opaque
  unfolding more-is

  allowed : List Request
  allowed = 1 answers-within 4 ∷ []

  accepted : replay-all {first = 1} {t = deep} (having-spent (spent allowed (by-rounds 1 deep))) ≡ serve allowed (by-rounds 1 deep)
  accepted = refl

  refused : replay-all {first = 1} {t = deep} (having-spent (quotas allowed)) ≡ serve allowed (by-rounds 1 deep)
  refused = refl
