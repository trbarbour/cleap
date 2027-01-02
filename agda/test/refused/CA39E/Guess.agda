{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA39E.Guess where

open import Kics.Base
open import CA38H.Controls using (shown)
open import CA38H.View
open import CA39E.Controls using (solve)

neighbour : solve (add (two 0 1) blank) ≡ shown 8 8 0 1 0
neighbour = refl

guess : solve blank ≡ shown 8 8 0 1 0
guess = refl
