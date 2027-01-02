{-# OPTIONS --safe --cubical-compatible #-}

-- A user of CA37G.Capped who claims that an unfinished count says what it says from `unknown`. Finished, the two agree.
-- expect: UnequalTerms
-- because: 8 != 14
module CA37G.CappedIsDefault where

open import Kics.Base
open import CA35R.Controls using (in-a-ring)
open import CA37G.Capped using (capped ; high ; turn)
open import CA37G.Packed using (unknown)

accepted : high (turn 11 (capped in-a-ring)) ≡ high (turn 11 (unknown in-a-ring))
accepted = refl

wrong : high (turn 5 (capped in-a-ring)) ≡ high (turn 5 (unknown in-a-ring))
wrong = refl
