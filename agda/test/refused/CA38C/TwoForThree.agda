{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: two of the three answers are said to leave the wanted rows. The row (0 , 0 , 0) is still there.
-- expect: UnequalTerms
-- because: of type List
module CA38C.TwoForThree where

open import Kics.Base
open import CA35C.Asked
open import CA37C.Rows
open import CA38C.Controls

accepted : Does [] 1 third 0 three-answers
accepted = refl

tail : Answers → Answers
tail []      = []
tail (_ ∷ q) = q

refused : Does [] 1 third 0 (tail three-answers)
refused = refl
