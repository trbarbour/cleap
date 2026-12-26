{-# OPTIONS --safe --cubical-compatible #-}

-- Alike for a caller who sees statuses, and not for one who sees answers too.
-- expect: UnequalTerms
-- because: [] != 2 ∷ []
module CA22C.WithAnswers where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA20J.Checkpoint using (probe)
open import CA22C.Observing
open import CA22C.Controls using (from; replies)

opaque
  unfolding more-is

  accepted : statuses (1 answers-within 1 ∷ []) (from 0) ≡ statuses (1 answers-within 1 ∷ []) (from 2)
  accepted = refl

  refused : replies (1 answers-within 1 ∷ []) (from 0) ≡ replies (1 answers-within 1 ∷ []) (from 2)
  refused = refl
