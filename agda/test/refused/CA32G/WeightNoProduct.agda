{-# OPTIONS --safe --cubical-compatible #-}

-- A weight that isn't a product over the positions, where a table is wanted.
-- expect: UnequalTerms
-- because: when checking that the expression diagonal has type
module CA32G.WeightNoProduct where

open import Kics.Base
open import CA27F.Controls using (two-of)
open import CA31G.OfBlocks using (mass)
open import CA32G.Controls
open import CA32G.Product

accepted : Nat
accepted = mass diagonal (two-of [])

refused : Nat
refused = product-mass diagonal (two-of [])
