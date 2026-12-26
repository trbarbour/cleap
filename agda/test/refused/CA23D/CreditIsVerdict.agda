{-# OPTIONS --safe --cubical-compatible #-}

-- Out of credit, taken for a verdict on the number.
-- expect: UnequalTerms
-- because: out-of-credit 2 != no-such-number of type Shown Nat
module CA23D.CreditIsVerdict where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA23D.Limited hiding (refused)
open import CA23D.Controls

opaque
  unfolding more-counted from-list

  accepted : from deep list 10 9 (work 9 ∷ []) ≡ (no-such-number , 9) ∷ []
  accepted = refl

  refused : from deep list 10 8 (work 9 ∷ []) ≡ (no-such-number , 8) ∷ []
  refused = refl
