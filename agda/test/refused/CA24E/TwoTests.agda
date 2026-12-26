{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24E: the example of the review needs three tests, and not two.
-- expect: UnequalTerms
-- because: 3 != 2
module CA24E.TwoTests where

open import Kics.Base
open import CA24E.Counted

accepted : tests (paymentsᶜ 121 120 60 100) ≡ 3
accepted = refl

wrong : tests (paymentsᶜ 121 120 60 100) ≡ 2
wrong = refl
