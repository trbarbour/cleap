{-# OPTIONS --safe --cubical-compatible #-}

-- A counter that takes the opening of a round for free. It reports 2 where the request
-- made 3 transitions: the round, a choice that is put off, and a side that fails.
-- expect: UnequalTerms
-- because: 3 != 2
module CA21A.OneShort where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA12A.Controls using (deep)
open import CA19J.Controls using (hasty)
open import CA21A.Counting

second : ReplyIn compressed Nat
second = more-countedᶜ (1 answers-within 3) (left-in (serve-counted-in compressed hasty (by-rounds-in compressed 1 deep)))

opaque
  unfolding more-countedᶜ

  accepted : transitions-in second ≡ 3
  accepted = refl

  refused : transitions-in second ≡ 2
  refused = refl
