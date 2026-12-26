{-# OPTIONS --safe --cubical-compatible #-}

-- The second step on a repeated key costs nothing, and the route of the end doesn't have it.
-- expect: UnequalTerms
-- because: (false ∷ [] , false) ∷ [] ++ [] != [] of type
module CA22D.PresetKept where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (search ; answers)
open import CA14C.Program using (map)
open import CA18D.Word using (length)
open import CA19B.Plan using (tree)
open import CA20D.Account using (position)
open import CA20D.Controls using (a ; b)
open import CA22D.Stands
open import CA22D.Controls

accepted : each (items 1 again) (stands-for []) ≡ halted-now 1 again
accepted = refl

refused : each (items 1 again) (λ h → map (position h ++_) (prefixes h)) ≡ halted-now 1 again
refused = refl
