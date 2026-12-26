{-# OPTIONS --safe --cubical-compatible #-}

-- The number at a cut isn't the number of the whole search.
-- expect: UnequalTerms
-- because: 8 != 12 of type Nat
module CA23I.CutAsFinal where

open import Kics.Base
open import CA23I.Cases
open import CA23I.Controls

accepted : at-fuel 2 [] cut-left ≡ at-fuel 9 [] cut-left
accepted = refl

refused : at-fuel 1 [] cut-left ≡ at-fuel 9 [] cut-left
refused = refl
