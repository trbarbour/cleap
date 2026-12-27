{-# OPTIONS --safe --cubical-compatible #-}

-- The solver isn't told that two positions have one key.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA26D.KeysForgotten where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA26D.Count
open import CA26D.Controls

accepted : without-keys 3 2 a-and-c [] ≡ different-tuples 3 2 a-and-c [] xyz []
accepted = refl

refused : without-keys 3 2 a-and-c [] ≡ different-tuples 3 2 a-and-c [] xyx []
refused = refl
