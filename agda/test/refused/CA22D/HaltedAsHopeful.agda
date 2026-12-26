{-# OPTIONS --safe --cubical-compatible #-}

-- No row satisfies the guard, but the assignments halt before it is tested.
-- expect: UnequalTerms
-- because: 4 != 0 of type Nat
module CA22D.HaltedAsHopeful where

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

accepted : sum (halting 2 (a , b , tt) 1 [] smallest) ≡ length (answers (search 2 [] (tree smallest)))
accepted = refl

refused : sum (halting 2 (a , b , tt) 1 [] hopeless) ≡ length (answers (search 2 [] (tree hopeless)))
refused = refl
