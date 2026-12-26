{-# OPTIONS --safe --cubical-compatible #-}

-- The client whose moves give the credit back, offered with the total of the right one.
-- expect: UnequalTerms
-- because: 16 != 12 of type Nat
module CA23D.CreditReset where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA23D.Compared
open import CA23D.Controls

opaque
  unfolding more-counted from-list

  accepted : total (from deep list 10 12 (rounds 2)) ≡ 12
  accepted = refl

  refused : total (reset deep list 10 12 (rounds 2)) ≡ 12
  refused = refl
