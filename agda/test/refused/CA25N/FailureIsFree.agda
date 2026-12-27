{-# OPTIONS --safe --cubical-compatible #-}

-- A test that failed is taken to have cost nothing.
-- expect: UnequalTerms
-- because: 90 != 100 of type Nat
module CA25N.FailureIsFree where

open import Kics.Base
open import CA25N.Controls
open import CA25N.Purse
open import CA25N.Restored
open import CA25N.Series

accepted : in-the-end whole (purse 100 100) (bad ∷ []) ≡ purse 90 94
accepted = refl

refused : in-the-end whole (purse 100 100) (bad ∷ []) ≡ purse 100 100
refused = refl
