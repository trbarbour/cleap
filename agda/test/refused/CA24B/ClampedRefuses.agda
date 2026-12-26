{-# OPTIONS --safe --cubical-compatible #-}

-- With compressed paths, the check that takes the end of the search for a number that is
-- too large. 10 is one more than the search has, and it takes 10 for the end.
-- expect: UnequalTerms
-- because: != invalid of type Verified compressed 1 deep 10
module CA24B.ClampedRefuses where

open import Kics.Base
open import CA11J.RoundsStores
open import CA12A.Controls using (deep)
open import CA24B.Checking
open import CA24B.Wrong

opaque
  unfolding go-on clamped

  accepted : go-on 100 (begin compressed 1 deep 10) ≡ invalid
  accepted = refl

  refused : clamped 100 (begin compressed 1 deep 10) ≡ invalid
  refused = refl
