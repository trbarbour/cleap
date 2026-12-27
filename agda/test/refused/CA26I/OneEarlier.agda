{-# OPTIONS --safe --cubical-compatible #-}

-- The first answer of `deep` comes with the third transition, and not with the second.
-- expect: UnequalTerms
-- because: 3 != 2 of type
module CA26I.OneEarlier where

open import Kics.Base
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (list; compressed; moreᶜ)
open import CA26I.Controls using (from)
open import CA26I.Right using (result)

opaque
  unfolding more moreᶜ

  accepted : result list 1 9 (from list 0) ≡ just 3
  accepted = refl

  refused : result list 1 9 (from list 0) ≡ just 2
  refused = refl
