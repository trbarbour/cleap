{-# OPTIONS --safe --cubical-compatible #-}

-- One factor for each free name. A free name that no coordinate depends on adds no tuple.
-- expect: UnequalTerms
-- because: 8 != 4 of type Nat
module CA24K.HiddenNameCounted where

open import Kics.Base
open import CA13H.Language using (_≐_)
open import CA24K.Controls

accepted : by-free-names 2 ⟪ a , c ⟫ (b ≐ c ∷ []) ≡ by-classes 2 ⟪ a , c ⟫ (b ≐ c ∷ [])
accepted = refl

refused : by-free-names 2 ⟪ a , c ⟫ [] ≡ by-classes 2 ⟪ a , c ⟫ []
refused = refl
