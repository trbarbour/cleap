{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31P: a hint can't bring a number. It names two blocks, and there is no place for a third
-- thing.
-- expect: UnequalTerms
-- because: Nat !=<
module CA31P.HintAsNumber where

open import Kics.Base
open import CA31P.Controls using (a ; b)
open import CA31P.Hints using (Hints)

accepted : Hints 3
accepted = (a , b) ∷ []

number : Nat
number = 2

wrong : Hints 3
wrong = (a , number) ∷ []
