{-# OPTIONS --safe --cubical-compatible #-}

-- The places of one plan for another plan with the same first row
-- expect: UnequalTerms
-- because: inl other-plan !=
module CA33I.OtherHeader where

open import Kics.Base
open import CA32I.Controls using (tied ; free)
open import CA33I.Controls
open import CA33I.Together

going-on : Unfit ⊎ List (Maybe (List (List Bool)))
going-on = inr (just ((false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) ∷ just ((true ∷ true ∷ []) ∷ []) ∷ [])

accepted : rests tied 5 [] (with-header 2 tied 5 (0 ∷ []) two-rows) ≡ going-on
accepted = refl

refused : rests tied 5 [] (with-header 2 free 5 (0 ∷ []) two-rows) ≡ going-on
refused = refl
