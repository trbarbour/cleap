{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F: the interval of the odd sums has two numbers, so the question for all four can't be left out. In CA33E's planes it can.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA35F.StillAsked where

open import Kics.Base
open import CA31D.Controls using (odd-sum)
open import CA33E.Controls using (forced-one)
open import CA35F.Controls
open import CA35F.Fourth

accepted : Answer.asked (of-four afresh forced-one) ≡ false
accepted = refl

refused : Answer.asked (of-four afresh odd-sum) ≡ false
refused = refl
