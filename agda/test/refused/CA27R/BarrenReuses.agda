{-# OPTIONS --safe --cubical-compatible #-}

-- The forecast is right, and a record is said to serve two successes.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA27R.BarrenReuses where

open import Kics.Base
open import CA26M.Controls using (counts)
open import CA27R.Programs using (barrenᴸ)
open import CA27R.Choice
open import CA27R.Controls

accepted : counts 9 [] (fields (at barrenᴸ 2)) ≡ (3 , 3)
accepted = refl

refused : counts 9 [] (fields (at barrenᴸ 2)) ≡ (2 , 3)
refused = refl
