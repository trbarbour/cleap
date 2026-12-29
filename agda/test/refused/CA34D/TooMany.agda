{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D: sets that share a number outside the interval don't have the fourteen numbers.
-- expect: UnequalTerms
-- because: 20 != 16 of type Nat
module CA34D.TooMany where

open import Kics.Base
open import CA33E.Controls using (with-two-more)
open import CA33E.Interval
open import CA33E.Tight using (regions)
open import CA34D.Controls

accepted : Proper.w (numbers-with (regions with-two-more 4)) ≡ 16
accepted = refl

refused : Proper.w (numbers-with (regions with-two-more 5)) ≡ 16
refused = refl
