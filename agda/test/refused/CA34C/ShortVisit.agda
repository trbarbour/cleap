{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C: the ten sums that were made, taken for the number of uses. There are 1,024 uses.
-- expect: UnequalTerms
-- because: 1024 != 10 of type Nat
module CA34C.ShortVisit where

open import Kics.Base
open import CA33C.Written using (terms)
open import CA34C.Balanced

accepted : way-down (many 1023 1023) ≡ 10
accepted = refl

refused : terms (many 1023 1023) ≡ 10
refused = refl
