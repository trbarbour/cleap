{-# OPTIONS --safe --cubical-compatible #-}

-- Notes that don't say whether the search is over. One failure is left in the first place
-- and nothing in the second, and a look with quota 0 shows it.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA23C.WithoutEnd where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA23C.Trace
open import CA23C.Controls using (from; endless)

opaque
  unfolding more-is

  accepted : endless (trace 0 (from 8)) ≡ endless (trace 0 (from 9))
  accepted = refl

  refused : replies (steps 0) (from 8) ≡ replies (steps 0) (from 9)
  refused = refl
