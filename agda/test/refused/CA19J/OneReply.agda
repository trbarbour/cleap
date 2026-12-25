{-# OPTIONS --safe --cubical-compatible #-}

-- Two histories with one mark. What is still to come is the same, but not the next reply to a
-- small quota: one history had already searched past the failures.
-- expect: UnequalTerms
module CA19J.OneReply where

open import Kics.Base
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA19J.Controls
open import CA19J.Marks

opaque
  unfolding more-is

  accepted : suffix (marked-at 1 deep hasty) ≡ suffix (marked-at 1 deep patient)
  accepted = refl

  refused : next-reply hasty ≡ next-reply patient
  refused = refl
