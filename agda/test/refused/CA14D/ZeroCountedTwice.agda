{-# OPTIONS --safe --cubical-compatible #-}

-- For 0 the two ends are one payment. For 2 they are two.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA14D.ZeroCountedTwice where

open import Kics.Base
open import CA14D.Solver

accepted : count (affordable 2 2 2 3) ≡ 2
accepted = refl

refused : count (affordable 0 2 2 4) ≡ 2
refused = refl
