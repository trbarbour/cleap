{-# OPTIONS --safe --cubical-compatible #-}

-- A checkpoint replayed with a request for the answers that were delivered, and not for one
-- more. The search stops at the last of them, before the failures that followed it.
-- expect: UnequalTerms
-- because: [] != false ∷ []
module CA19J.StopsEarly where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA19J.Controls

opaque
  unfolding more-is

  accepted : more (2 answers-within 6) (by-rounds 1 deep) ≡ serve patient (by-rounds 1 deep)
  accepted = refl

  same-answers : fst (more (1 answers-within 6) (by-rounds 1 deep)) ≡ fst (serve patient (by-rounds 1 deep))
  same-answers = refl

  refused : more (1 answers-within 6) (by-rounds 1 deep) ≡ serve patient (by-rounds 1 deep)
  refused = refl
