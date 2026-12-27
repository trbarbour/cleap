{-# OPTIONS --safe --cubical-compatible #-}

-- One name that is read is left out of the key, and still the two histories are said to be told apart.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA27N.NameLeftOut where

open import Kics.Base
open import Kics.Runtime
open import CA27N.Again
open import CA27N.Controls
open import CA27N.Reads

accepted : passes-on (k₂ ∷ k₁ ∷ []) of-0 of-1 ≡ false
accepted = refl

refused : passes-on (k₁ ∷ []) of-0 of-1 ≡ false
refused = refl
