{-# OPTIONS --safe --cubical-compatible #-}

-- A record made with less fuel is said to serve a success that has more.
-- expect: UnequalTerms
-- because: 7 != 5 of type Nat
module CA27N.FuelLeftOut where

open import Kics.Base
open import Kics.Runtime
open import CA27N.Again
open import CA27N.Controls
open import CA27N.Reads

accepted : served-from 2 1 ≡ search 1 [] two-deep
accepted = refl

refused : served-from 1 2 ≡ search 2 [] two-deep
refused = refl
