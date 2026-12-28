{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: false != true
--
-- A path that says no at the first of two keys never comes to the last one.
module CA30C.MissingLast where

open import Kics.Base
open import CA30C.Controls using (two; x₀; x₁)
open import CA30C.Path using (path-route?)
open import CA30C.Use using (shown)

-- A path that says no at the last key has met it.
neighbour : shown (path-route? ((x₁ , false) ∷ []) two) ≡ true
neighbour = refl

claim : shown (path-route? ((x₀ , false) ∷ []) two) ≡ true
claim = refl
