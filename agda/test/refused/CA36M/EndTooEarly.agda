{-# OPTIONS --safe --cubical-compatible #-}

-- An end before the last known entry. Just behind it is possible.
-- expect: UnequalTerms
-- because: nothing != just 23 of type Maybe Nat
module CA36M.EndTooEarly where

open import Kics.Base
open import CA35M.Controls using (one-each)
open import CA36M.Partial
open import CA36M.Controls

at-the-end : reserve 8 seven (just 7) (one-each 4) ≡ just 23
at-the-end = refl

before-it : reserve 8 seven (just 6) (one-each 4) ≡ just 23
before-it = refl
