{-# OPTIONS --safe --cubical-compatible #-}

-- A declined move, taken for a verdict on the number.
-- expect: UnequalTerms
-- because: declined 8 1 != passed no-such-number of type Seen Nat
module CA24A.DeclinedIsInvalid where

open import Kics.Base
open import CA11J.RoundsStores using (list; compressed)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited hiding (refused)
open import CA23D.Controls using (one)
open import CA24A.Declining
open import CA24A.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : seen-by when-ready pairs list 9 9 (work 9 ∷ move-to compressed ∷ []) ≡ (passed no-such-number , 8) ∷ (passed no-such-number , 0) ∷ []
  accepted = refl

  refused : seen-by when-ready pairs list 8 9 (work 9 ∷ move-to compressed ∷ []) ≡ (passed there , 8) ∷ (passed no-such-number , 0) ∷ []
  refused = refl
