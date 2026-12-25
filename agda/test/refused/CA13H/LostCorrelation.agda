{-# OPTIONS --safe --cubical-compatible #-}

-- Each unknown of `equal` can be true and each can be false. They can't differ.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA13H.LostCorrelation where

open import Kics.Base
open import CA13H.Query
open import CA13H.Controls

accepted : (can 2 equal ((x₂ , true) ∷ []) ≡ true) × (can 2 equal ((y₂ , false) ∷ []) ≡ true) × (can 2 equal ((x₂ , true) ∷ (y₂ , true) ∷ []) ≡ true)
accepted = refl , refl , refl

refused : can 2 equal ((x₂ , true) ∷ (y₂ , false) ∷ []) ≡ true
refused = refl
