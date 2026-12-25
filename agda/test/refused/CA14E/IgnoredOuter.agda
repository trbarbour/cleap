{-# OPTIONS --safe --cubical-compatible #-}

-- The outer choice doesn't count where the arm doesn't read it.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA14E.IgnoredOuter where

open import Kics.Base
open import CA14E.Programs
open import CA14E.Cases

control : answers-of secondApartᴸ ≡ (1 , 1 , 0)
control = refl

wrong : answers-of secondApartᴸ ≡ (2 , 2 , 0)
wrong = refl
