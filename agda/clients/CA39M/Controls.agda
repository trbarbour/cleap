{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Controls where

open import Kics.Base
open import CA35M.Traces using (Trace)
open import CA38M.Kind

nine ten : Trace
nine = false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []
ten = false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []

last-three : kind-of 2 false nine ≡ both 3
last-three = refl

after : kind-of 2 false ten ≡ both 2
after = refl

early-end : kind-of 2 true [] ≡ over
early-end = refl

no-run : kind-of 2 true (false ∷ []) ≡ impossible
no-run = refl

empty-here : kind-of 2 false [] ≡ both 2
empty-here = refl
