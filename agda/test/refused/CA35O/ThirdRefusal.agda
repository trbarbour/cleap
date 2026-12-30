{-# OPTIONS --safe --cubical-compatible #-}

-- Three pages of one row that are refused for their final flag, with eight units. They cost nine.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA35O.ThirdRefusal where

open import Kics.Base
open import CA32O.Controls using (liar)
open import CA34O.Budgeted using (budget)
open import CA35O.Metered
open import CA35O.Controls

refused-with : (work : Nat) → Nat
refused-with w = by (from one-row (λ _ → liar) 5 0 (budget 9 9 9) w)
  where
  by : Begun → Nat
  by (begun x) = refusals x
  by _         = 0

accepted : refused-with 9 ≡ 3
accepted = refl

refused′ : refused-with 8 ≡ 3
refused′ = refl
