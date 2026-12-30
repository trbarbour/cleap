{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R: with sets that aren't closed the test for 0 is wrong. Here nothing is in all four, and 0 is ruled out.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA34R.AnySets where

open import Kics.Base
open import CA31D.Controls using (even-sum)
open import CA33E.Tight using (counted)
open import CA34E.Right using (numbers-of)
open import CA34R.Controls
open import CA34R.Zero

accepted : zero-open? (numbers-of even-sum) ≡ true
accepted = refl

refused : zero-open? (counted none-shared) ≡ true
refused = refl
