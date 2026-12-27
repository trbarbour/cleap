{-# OPTIONS --safe --cubical-compatible #-}

-- One entry is missing for the first record, and those made for it are said to cost nothing.
-- expect: UnequalTerms
-- because: 5 != 3 of type Nat
module CA27R.AbandonedIsFree where

open import Kics.Base
open import CA21N.Programs using (capturedᴸ)
open import CA27R.Choice
open import CA27R.Controls

accepted : made limited 2 (at capturedᴸ 2) ≡ 5
accepted = refl

refused : made limited 2 (at capturedᴸ 2) ≡ 3
refused = refl
