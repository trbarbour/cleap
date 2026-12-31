{-# OPTIONS --safe --cubical-compatible #-}

-- One answer among five entries, at the fifth. Its credit offered for the one with the answer at the third.
-- expect: UnequalTerms
-- because: 23 != 21 of type Nat
module CA36M.SameTotals where

open import Kics.Base
open import CA35M.Controls using (one-each)
open import CA36M.Partial
open import CA36M.Controls

at-the-fifth : reserve 8 fifth nothing (one-each 3) ≡ just 21
at-the-fifth = refl

at-the-third : reserve 8 third nothing (one-each 3) ≡ just 21
at-the-third = refl
