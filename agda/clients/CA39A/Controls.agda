{-# OPTIONS --safe --cubical-compatible #-}

module CA39A.Controls where

open import Kics.Base
open import CA35B.Language
open import CA39A.Count
open import CA39A.Minimum

cost : Condition → Nat → Nat
cost H b = len (guards (minimum H b))

nothing-wanted : guards (minimum (λ _ _ → false) 0) ≡ ((0 , 0) ∷ [])
nothing-wanted = refl

everything : cost (λ _ _ → true) 0 ≡ 0
everything = refl

-- The zero at x = 1 needs continuation at 0 but no stop at 1.
-- Only (1,0) and (2,0) are wanted.
short : Condition
short = meant (y-equals 0 ∷ x-differs 0 ∷ [])

zero-ended : cost short 2 ≡ 0
zero-ended = refl

tie : Condition
tie 1 0 = true
tie 1 1 = true
tie 2 2 = true
tie _ _ = false

last-stop : guards (minimum tie 2) ≡ ((2 , 1) ∷ [])
last-stop = refl

five : cost (holds (y-equals 1)) 3 ≡ 5
five = refl
