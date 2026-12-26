{-# OPTIONS --safe --cubical-compatible #-}

-- A stopped path counts as nothing now. That is not its eventual number.
-- expect: UnequalTerms
-- because: 2 != 6 of type Nat
module CA20E.CutAsFinal where

open import Kics.Base
open import CA20E.Fuel using (eventual)
open import CA20E.Controls

accepted : at-fuel 2 [] cut-left ≡ eventual 2 1 key key-distinct [] cut-left
accepted = refl

refused : at-fuel 1 [] cut-left ≡ eventual 2 1 key key-distinct [] cut-left
refused = refl
