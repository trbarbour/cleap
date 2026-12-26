{-# OPTIONS --safe --cubical-compatible #-}

-- The check that hands a whole call to CA22A's `after-transitions` and doesn't notice the
-- end. 10 is one more than the search has, and it takes 10 for the end.
-- expect: UnequalTerms
-- because: != invalid of type Verified 1 deep 10
module CA23B.ClampedRefuses where

open import Kics.Base
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA22A.Replay using (after-transitions)
open import CA23B.Forgetful
open import CA23B.Clamped

opaque
  unfolding go-on after-transitions clamped

  accepted : go-on 100 (begin 1 deep 10) ≡ invalid
  accepted = refl

  refused : clamped 100 (begin 1 deep 10) ≡ invalid
  refused = refl
