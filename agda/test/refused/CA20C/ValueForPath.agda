{-# OPTIONS --safe --cubical-compatible #-}

-- Equal answers are not the same path, so a value does not say which assignments belong to it.
-- expect: UnequalTerms
-- because: routes (inl refl) ≡ routes (inr (inl refl))
module CA20C.ValueForPath where

open import Kics.Base
open import CA19B.Plan using (Route)
open import CA20C.Controls

accepted : routes (inl refl) ≡ (x , false) ∷ (y , false) ∷ []
accepted = refl

refused : routes (inl refl) ≡ routes (inr (inl refl))
refused = refl
