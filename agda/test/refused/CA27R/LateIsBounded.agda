{-# OPTIONS --safe --cubical-compatible #-}

-- Three ways through the shared draws with three entries each, for a program whose shared draws come last.
-- expect: UnequalTerms
-- because: 18 != 9 of type Nat
module CA27R.LateIsBounded where

open import Kics.Base
open import CA26M.Programs using (lateᴸ)
open import CA27R.Choice
open import CA27R.Controls

accepted : made limited 3 (at lateᴸ 2) ≡ 18
accepted = refl

refused : made limited 3 (at lateᴸ 2) ≡ 9
refused = refl
