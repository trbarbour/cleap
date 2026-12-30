{-# OPTIONS --safe --cubical-compatible #-}

-- The rows of a right page whose check isn't finished, offered as given out. One unit more finishes it.
-- expect: UnequalTerms
-- because: [] != one ∷ two ∷ three ∷ [] of type List Row
module CA35O.HalfPage where

open import Kics.Base
open import CA31O.Sequence using (Row)
open import CA31O.Controls using (one ; two ; three)
open import CA33O.Controls using (always-honest)
open import CA34O.Budgeted using (budget)
open import CA35O.Metered
open import CA35O.Controls

rows : Begun → List Row
rows (begun x) = given x
rows _         = []

accepted : rows (from all-rows always-honest 5 0 (budget 9 8 1) 5) ≡ one ∷ two ∷ three ∷ []
accepted = refl

refused′ : rows (from all-rows always-honest 5 0 (budget 9 8 1) 4) ≡ one ∷ two ∷ three ∷ []
refused′ = refl
