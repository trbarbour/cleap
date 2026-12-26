{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N: with two bounds that differ, the exchanged list answers another request.
-- expect: UnequalTerms
-- because: 2 != 1
module CA23N.SameBounds where

open import Kics.Base
open import CA23N.Line
open import CA23N.Choice

accepted : answers-of 2 1 2 3 ≡ exchanged (answers-of 2 2 1 3)
accepted = refl

wrong : answers-of 2 2 1 3 ≡ exchanged (answers-of 2 2 1 3)
wrong = refl
