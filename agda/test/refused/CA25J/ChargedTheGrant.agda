{-# OPTIONS --safe --cubical-compatible #-}

-- One transition too many, checked by CA24B's walk alone: it doesn't know that only one of two
-- was made. This client's charge is taken for its own.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA25J.ChargedTheGrant where

open import Kics.Base
open import CA11J.RoundsStores using (compressed)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (work; suspended; no-such-number)
open import CA24A.Declining using (passed)
open import CA25J.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : seen-in deep compressed 10 12 (work 8 ∷ work 8 ∷ []) ≡ (passed (suspended 2) , 8) ∷ (passed no-such-number , 1) ∷ []
  accepted = refl

  refused : grant-in deep compressed 10 12 (work 8 ∷ work 8 ∷ []) ≡ (passed (suspended 2) , 8) ∷ (passed no-such-number , 1) ∷ []
  refused = refl
