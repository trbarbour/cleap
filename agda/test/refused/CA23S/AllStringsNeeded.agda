{-# OPTIONS --safe --cubical-compatible #-}

-- A selection with one name twice never shows all four bit strings, so 2^j isn't the size to wait for.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA23S.AllStringsNeeded where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA15B.Count using (twice^)
open import CA21J.Controls using (both)
open import CA23S.Controls

accepted : size (can-be both []) ≡ twice^ 2
accepted = refl

refused : size (can-be x-twice []) ≡ twice^ 2
refused = refl
