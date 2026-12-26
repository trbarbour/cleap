{-# OPTIONS --safe --cubical-compatible #-}

-- One unit of the block is paid, so its item stands for two halted ends.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA22D.ItemAsEnd where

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

accepted : length (items 0 smallest) ≡ length (halted-now 0 smallest)
accepted = refl

refused : length (items 1 smallest) ≡ length (halted-now 1 smallest)
refused = refl
