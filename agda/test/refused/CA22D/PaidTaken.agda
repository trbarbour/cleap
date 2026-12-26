{-# OPTIONS --safe --cubical-compatible #-}

-- The paid key isn't decided for the item: its assignments have both bits.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA22D.PaidTaken where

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

accepted : less-paid 2 (a , b , tt) (items 0 smallest) ≡ sum (halting 2 (a , b , tt) 0 [] smallest)
accepted = refl

refused : less-paid 2 (a , b , tt) (items 1 smallest) ≡ sum (halting 2 (a , b , tt) 1 [] smallest)
refused = refl
