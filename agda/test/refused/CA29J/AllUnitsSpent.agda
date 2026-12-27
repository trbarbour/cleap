{-# OPTIONS --safe --cubical-compatible #-}

-- A decided question hands its units back. An undecided one has none left.
-- expect: UnequalTerms
-- because: 8 != 0 of type Nat
module CA29J.AllUnitsSpent where

open import Kics.Base
open import CA28F.Controls using (deep)
open import CA29J.Controls

accepted : Shown.left (at-least 7 2 deep) ≡ 0
accepted = refl

refused : Shown.left (at-least 4 9 deep) ≡ 0
refused = refl
