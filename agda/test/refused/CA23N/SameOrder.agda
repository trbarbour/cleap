{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N: exchanging the two numbers of each pair doesn't give the same list.
-- expect: UnequalTerms
-- because: 1 != 0
module CA23N.SameOrder where

open import Kics.Base
open import CA23N.Line
open import CA23N.Choice

accepted : answers-of 1 1 1 2 ≡ backwards (mapped swap (answers-of 1 1 1 2))
accepted = refl

wrong : answers-of 1 1 1 2 ≡ mapped swap (answers-of 1 1 1 2)
wrong = refl
