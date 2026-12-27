{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L: with coins of 2 and 3, the two ways to pay 9 can cost the same.
-- expect: UnequalTerms
-- because: 4 != 5
module CA25L.StrictRise where

open import Kics.Base
open import CA24G.Price using (price)

accepted : price 3 3 (3 , 1) ≡ 4
accepted = refl

wrong : price 3 3 (0 , 3) ≡ 5
wrong = refl
