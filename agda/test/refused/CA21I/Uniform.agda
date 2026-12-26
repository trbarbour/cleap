{-# OPTIONS --safe --cubical-compatible #-}

-- One multiplier fits the rows with x false, and not those with x true.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA21I.Uniform where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA19D.Controls using (x-is)
open import CA20E.Controls using (key ; key-distinct)
open import CA21I.Count
open import CA21I.Exact
open import CA21I.Controls

accepted : at-fuel 1 (x-is false) (chosen y-private) ≡ visible-now (x-is false) y-private * 1
accepted = refl

refused : at-fuel 1 (x-is true) (chosen y-private) ≡ visible-now (x-is true) y-private * 1
refused = refl
