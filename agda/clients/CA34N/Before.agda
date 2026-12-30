{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N: the comparison of two fuels that CA31I.Place had until 29 December 2026. It takes one unit off both
-- numbers until one of them is zero. `same-as-before` is the proof that nothing but the time has changed: CA31I's
-- `same-nat`, now the builtin, gives the same answer for all numbers.
module CA34N.Before where

open import Kics.Base
open import CA31I.Place using (same-nat)

unit-by-unit : Nat → Nat → Bool
unit-by-unit zero    zero    = true
unit-by-unit zero    (suc _) = false
unit-by-unit (suc _) zero    = false
unit-by-unit (suc a) (suc b) = unit-by-unit a b

same-as-before : (a b : Nat) → same-nat a b ≡ unit-by-unit a b
same-as-before zero    zero    = refl
same-as-before zero    (suc _) = refl
same-as-before (suc _) zero    = refl
same-as-before (suc a) (suc b) = same-as-before a b
