{-# OPTIONS --safe --cubical-compatible #-}

-- The sums of each position multiplied, though one name is at three positions.
-- expect: UnequalTerms
-- because: 94 != 300 of type Nat
module CA32G.PositionsApart where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA32G.Controls
open import CA32G.Product

accepted : product-mass (table , (1 , 4)) three-names ≡ (2 + 3) * ((5 + 7) * (1 + 4))
accepted = refl

refused : product-mass (table , (1 , 4)) three-times ≡ (2 + 3) * ((5 + 7) * (1 + 4))
refused = refl
