{-# OPTIONS --safe --cubical-compatible #-}

-- Two cases that overlap count the completion with both literals twice.
-- expect: UnequalTerms
-- because: 4 != 3 of type Nat
module CA21I.Overlap where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA19D.Controls using (x-is)
open import CA20E.Controls using (key ; key-distinct)
open import CA21I.Count
open import CA21I.Exact
open import CA21I.Controls

accepted : overlapping (x-is false) ≡ at-fuel 1 (x-is false) (chosen y-private)
accepted = refl

refused : overlapping [] ≡ at-fuel 1 [] (chosen y-private)
refused = refl
