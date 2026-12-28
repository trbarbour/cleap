{-# OPTIONS --safe --cubical-compatible #-}

-- Every free class counted, also the hidden one: each tuple is weighed twice.
-- expect: UnequalTerms
-- because: 10 != 5 of type Nat
module CA32G.HiddenTwice where

open import Kics.Base
open import CA13H.Store using (start)
open import CA27F.Controls using (one-of)
open import CA29F.Weights using (whole)
open import CA32G.Controls
open import CA32G.Product

accepted : whole 2 (start 2) ((tt , (2 , 3)) , (1 , 0)) ≡ product-mass first-only (one-of [])
accepted = refl

refused : whole 2 (start 2) ((tt , (2 , 3)) , (1 , 1)) ≡ product-mass first-only (one-of [])
refused = refl
