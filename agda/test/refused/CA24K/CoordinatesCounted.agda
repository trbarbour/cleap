{-# OPTIONS --safe --cubical-compatible #-}

-- One factor for each coordinate. It is wrong when two of them are equal, here through a name that isn't selected.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA24K.CoordinatesCounted where

open import Kics.Base
open import CA13H.Language using (_≐_)
open import CA24K.Controls

accepted : by-coordinates 2 ⟪ a , c ⟫ (a ≐ b ∷ []) ≡ by-classes 2 ⟪ a , c ⟫ (a ≐ b ∷ [])
accepted = refl

refused : by-coordinates 2 ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ []) ≡ by-classes 2 ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ [])
refused = refl
