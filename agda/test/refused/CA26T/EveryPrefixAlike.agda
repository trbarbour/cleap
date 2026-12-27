{-# OPTIONS --safe --cubical-compatible #-}

-- An impossible prefix is taken to have as many solutions as the others.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA26T.EveryPrefixAlike where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA20C.Controls using (x ; y ; xyz)
open import CA26T.Controls
open import CA26T.Prefixes

accepted : size (under both-equal ((y , true) ∷ (x , true) ∷ [])) ≡ 2
accepted = refl

refused : size (under both-equal ((y , true) ∷ (x , false) ∷ [])) ≡ 2
refused = refl
