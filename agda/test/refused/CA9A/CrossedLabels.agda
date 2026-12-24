{-# OPTIONS --safe --cubical-compatible #-}

-- The canonical route accepts a map by its two labels. The crossed map has an inverse, and fails at the first label.
-- expect: UnequalTerms
-- because: c1 != c0
module CA9A.CrossedLabels where

open import Kics.Base
open import Interface.Choice
open import CA9A.Labels

accepted : (s : Side) → straightTo s ≡ relabel sides codes s
accepted = relabel-justify sides codes straightTo ((λ _ → refl) , (λ _ → refl))

refused : (s : Side) → crossedTo s ≡ relabel sides codes s
refused = relabel-justify sides codes crossedTo ((λ _ → refl) , (λ _ → refl))
