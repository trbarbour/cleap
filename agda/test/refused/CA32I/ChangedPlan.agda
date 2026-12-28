{-# OPTIONS --safe --cubical-compatible #-}

-- The text of one plan for another plan with the same first row.
-- expect: UnequalTerms
-- because: inl other-plan !=
module CA32I.ChangedPlan where

open import Kics.Base
open import CA32I.Controls
open import CA32I.Codec
open import CA32I.Saved

going-on : Refusal ⊎ List (List Bool)
going-on = inr ((false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])

accepted : rest tied 5 [] (first-row (put code tied []) at-first) ≡ going-on
accepted = refl

refused : rest tied 5 [] (first-row (put code free []) at-first) ≡ going-on
refused = refl
