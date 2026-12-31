{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a solve that finds nothing in common isn't paid
-- expect: UnequalTerms
-- because: 14 != 12
module CA37G.EmptyIsFree where

open import Kics.Base
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points ; four-and-one)
open import CA37G.Controls

accepted : Shown.solves (count four-and-one (99 ∷ [])) ≡ 14
accepted = refl

refused-one : Shown.solves (count four-and-one (99 ∷ [])) ≡ 12
refused-one = refl
