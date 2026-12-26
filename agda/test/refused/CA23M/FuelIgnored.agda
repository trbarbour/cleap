{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M: with four units of fuel the search reaches only the payment without twos.
-- expect: UnequalTerms
-- because: 4 != 0
module CA23M.FuelIgnored where

open import Kics.Base
open import CA23M.Direct

accepted : payments 5 4 2 4 ≡ (4 , 0) ∷ []
accepted = refl

wrong : payments 5 4 2 4 ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []
wrong = refl
