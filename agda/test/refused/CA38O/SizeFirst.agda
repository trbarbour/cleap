{-# OPTIONS --safe --cubical-compatible #-}

-- In e 12 x the second word is no numeral. No limit helps, so that is said, and not that 12 has too many digits.
-- expect: UnequalTerms
-- because: malformed != too-many-digits of type Verdict
module CA38O.SizeFirst where

open import Kics.Base
open import CA38O.Check

without : check 9 1 (101 ∷ 32 ∷ 49 ∷ 50 ∷ []) ≡ too-many-digits
without = refl

with-it : check 9 1 (101 ∷ 32 ∷ 49 ∷ 50 ∷ 32 ∷ 120 ∷ []) ≡ too-many-digits
with-it = refl
