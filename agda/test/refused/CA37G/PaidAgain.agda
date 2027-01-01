{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that the solves before a stop are paid again after it
-- expect: UnequalTerms
-- because: 11 != 21
module CA37G.PaidAgain where

open import Kics.Base
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points ; four-and-one)
open import CA37G.Controls

accepted : Shown.solves (count in-a-ring (10 ∷ 99 ∷ [])) ≡ 11
accepted = refl

refused-one : Shown.solves (count in-a-ring (10 ∷ 99 ∷ [])) ≡ 21
refused-one = refl
