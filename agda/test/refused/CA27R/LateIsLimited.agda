{-# OPTIONS --safe --cubical-compatible #-}

-- The shared draws come last, and the limited product is said to be chosen.
-- expect: UnequalTerms
-- because: ordinary != limited of type Product
module CA27R.LateIsLimited where

open import Kics.Base
open import CA26M.Programs using (earlyᴱ ; lateᴱ)
open import CA27R.Choice
open import CA27R.Controls

accepted : usual earlyᴱ ≡ limited
accepted = refl

refused : usual lateᴱ ≡ limited
refused = refl
