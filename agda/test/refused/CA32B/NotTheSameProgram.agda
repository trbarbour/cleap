{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B: a charge of three is the ordinary search by definition. A charge of two isn't, and needs the theorem.
-- expect: UnequalTerms
-- because: CA23Q.Use.quick-one k fuel
module CA32B.NotTheSameProgram where

open import Kics.Base
open import CA31A.Charge using (ask-charged)
open import CA32B.Dispatch

accepted : (k t b c fuel : Nat) → ask-any k t b c 3 fuel ≡ ask-charged t b c 3 fuel
accepted k t b c fuel = refl

refused : (k t b c fuel : Nat) → ask-any k t b c 2 fuel ≡ ask-charged t b c 2 fuel
refused k t b c fuel = refl
