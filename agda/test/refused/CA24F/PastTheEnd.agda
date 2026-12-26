{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24F: there is nothing one past the last payment.
-- expect: UnequalTerms
-- because: nothing != just (4 , 0)
module CA24F.PastTheEnd where

open import Kics.Base
open import CA24F.Jump

accepted : pair-at 2 5 4 2 6 ≡ just (4 , 0)
accepted = refl

wrong : pair-at 3 5 4 2 6 ≡ just (4 , 0)
wrong = refl
