{-# OPTIONS --safe --cubical-compatible #-}

-- The caller's preset bit left out of the universe. Then a complete list looks incomplete.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA23S.PresetForgotten where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA19D.Controls using (x-is)
open import CA21J.Controls using (just-x ; cut-left)
open import CA23S.Controls

accepted : size (seen-tuples 1 just-x [] cut-left) ≡ size (can-be just-x [])
accepted = refl

refused : size (seen-tuples 1 just-x (x-is true) cut-left) ≡ size (can-be just-x [])
refused = refl
