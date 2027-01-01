{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a ring is counted with ten solves
-- expect: UnequalTerms
-- because: 5 != 7
module CA37G.StopsEarly where

open import Kics.Base
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points ; four-and-one)
open import CA37G.Controls

accepted : Shown.from (count in-a-ring (11 ∷ [])) ≡ 7
accepted = refl

refused-one : Shown.from (count in-a-ring (10 ∷ [])) ≡ 7
refused-one = refl
