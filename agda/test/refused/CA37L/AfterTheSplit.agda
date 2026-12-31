{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L: a path can't go over a pair that is known to be empty.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA37L.AfterTheSplit where

open import Kics.Base
open import CA37L.Controls
open import CA37L.Paths

accepted : Path (without chain) m₁ m₂
accepted = here over linked refl refl

refused : Path (without ((m₁ , m₂) ∷ chain)) m₁ m₂
refused = here over linked refl refl
