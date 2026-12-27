{-# OPTIONS --safe --cubical-compatible #-}

-- Contradicting conditions leave no tuple, not the one empty tuple.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA24K.EmptyAsOne where

open import Kics.Base
open import CA13H.Language using (_is_)
open import CA24K.Controls

accepted : by-classes 0 tt (a is true ∷ []) ≡ 1
accepted = refl

refused : by-classes 0 tt (a is true ∷ a is false ∷ []) ≡ 1
refused = refl
