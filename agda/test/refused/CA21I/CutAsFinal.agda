{-# OPTIONS --safe --cubical-compatible #-}

-- The number at a cut isn't the number of the whole search.
-- expect: UnequalTerms
-- because: 2 != 5 of type Nat
module CA21I.CutAsFinal where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA19D.Controls using (x-is)
open import CA20E.Controls using (key ; key-distinct)
open import CA21I.Count
open import CA21I.Exact
open import CA21I.Controls

accepted : at-fuel 2 [] cut-left ≡ at-fuel 9 [] cut-left
accepted = refl

refused : at-fuel 1 [] cut-left ≡ at-fuel 9 [] cut-left
refused = refl
