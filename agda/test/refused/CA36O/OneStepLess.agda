{-# OPTIONS --safe --cubical-compatible #-}

-- The steps of two calls and of all but one of the third, offered for three rows.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA36O.OneStepLess where

open import Kics.Base
open import CA33O.Controls using (always-honest)
open import CA36O.Controls
open import CA36O.Stepped

pages-of : Begun → Nat
pages-of (begun x) = pages x
pages-of _         = 0

enough : pages-of (from counting always-honest 9 9 9 3 45) ≡ 3
enough = refl

one-less : pages-of (from counting always-honest 9 9 9 3 44) ≡ 3
one-less = refl
