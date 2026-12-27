{-# OPTIONS --safe --cubical-compatible #-}

-- If the pages of two sessions differ for 2 transitions, they needn't for 3.
-- expect: UnequalTerms
-- because: 0 != 1 of type
module CA26I.PagesAgree where

open import Kics.Base
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (list; compressed; moreᶜ)
open import CA23C.Controls using (numbers)
open import CA26I.Controls using (from)
open import CA26I.Wrong using (differ)

opaque
  unfolding more moreᶜ

  accepted : differ numbers list compressed (from list 0) (from compressed 1) 2 ≡ 1
  accepted = refl

  refused : differ numbers list compressed (from list 0) (from compressed 1) 3 ≡ 1
  refused = refl
