{-# OPTIONS --safe --cubical-compatible #-}

-- The zeros in front of e 007 are no digits. In e 700 they are.
-- expect: UnequalTerms
-- because: fine != too-many-digits of type Verdict
module CA38O.ZerosCount where

open import Kics.Base
open import CA38O.Check

behind : check 9 2 (101 ∷ 32 ∷ 55 ∷ 48 ∷ 48 ∷ []) ≡ too-many-digits
behind = refl

in-front : check 9 2 (101 ∷ 32 ∷ 48 ∷ 48 ∷ 55 ∷ []) ≡ too-many-digits
in-front = refl
