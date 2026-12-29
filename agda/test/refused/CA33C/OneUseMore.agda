{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C: a sum with one use of y too many, claimed to be the price for a charge of 2.
-- expect: UnequalTerms
-- because: 6 != 5
module CA33C.OneUseMore where

open import Kics.Base
open import Kics.Runtime
open import CA32B.Prices using (value)
open import CA33C.Written
open import CA33C.Right

accepted : value (long-price [] 2) 1 ≡ 5
accepted = refl

refused : value (long-price [] 3) 1 ≡ 5
refused = refl
