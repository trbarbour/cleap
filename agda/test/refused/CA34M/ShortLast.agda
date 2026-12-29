{-# OPTIONS --safe --cubical-compatible #-}

-- The three schedules of a one and two fours, offered as if all needed the same. The two before are right.
-- expect: UnequalTerms
-- because: 24 != 21 of type Nat
module CA34M.ShortLast where

open import Kics.Base
open import CA34M.Schedules

first-short : replay 8 (1 ∷ 4 ∷ 4 ∷ []) ≡ 21
first-short = refl

second-short : replay 8 (4 ∷ 1 ∷ 4 ∷ []) ≡ 21
second-short = refl

last-short : replay 8 (4 ∷ 4 ∷ 1 ∷ []) ≡ 21
last-short = refl
