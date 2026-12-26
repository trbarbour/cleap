{-# OPTIONS --safe --cubical-compatible #-}

-- Two visible rows, and three completions.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA21I.RowsAsExtensions where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA19D.Controls using (x-is)
open import CA20E.Controls using (key ; key-distinct)
open import CA21I.Count
open import CA21I.Exact
open import CA21I.Controls

accepted : visible-now (x-is false) y-private ≡ at-fuel 1 (x-is false) (chosen y-private)
accepted = refl

refused : visible-now [] y-private ≡ at-fuel 1 [] (chosen y-private)
refused = refl
