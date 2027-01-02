{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a credit in turns always pays as much as one turn with all of it
-- expect: UnequalTerms
-- because: 3 != 4
module CA38G.TurnsPayAll where

open import Kics.Base
open import CA37G.Controls using (Shown ; count)
open import CA38G.Controls using (early)

accepted : Shown.solves (count early (3 ∷ 1 ∷ [])) ≡ 3
accepted = refl

refused-one : Shown.solves (count early (3 ∷ 1 ∷ [])) ≡ 4
refused-one = refl
