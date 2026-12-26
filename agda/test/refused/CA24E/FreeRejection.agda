{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24E: finding too many ones is a step, though it returns nothing.
-- expect: UnequalTerms
-- because: 1 != 0
module CA24E.FreeRejection where

open import Kics.Base
open import CA24E.Counted

accepted : paymentsᶜ 10 4 2 6 ≡ counted 1 1 []
accepted = refl

wrong : paymentsᶜ 10 4 2 6 ≡ counted 1 0 []
wrong = refl
