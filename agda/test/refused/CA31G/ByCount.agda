{-# OPTIONS --safe --cubical-compatible #-}

-- The mass of a block, taken for its number of tuples. That is right for the weight 1 only.
-- expect: UnequalTerms
-- because: 12 != 2 of type Nat
module CA31G.ByCount where

open import Kics.Base
open import CA27F.Union using (tuples)
open import CA29D.Controls using (x-true)
open import CA31G.Controls
open import CA31G.OfBlocks

accepted : mass (λ _ → 1) x-true ≡ tuples x-true
accepted = refl

refused : mass tens x-true ≡ tuples x-true
refused = refl
