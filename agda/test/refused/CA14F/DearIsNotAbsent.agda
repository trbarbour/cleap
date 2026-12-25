{-# OPTIONS --safe --cubical-compatible #-}

-- The second payment exists and costs one unit more than the budget. That is another answer than no payment.
-- expect: UnequalTerms
-- because: no-such of type Said
module CA14F.DearIsNotAbsent where

open import Kics.Base
open import CA14F.Controls

accepted : ask 6 4 3 4 1 ≡ costs 1
accepted = refl

refused : ask 6 4 3 4 1 ≡ no-such
refused = refl
