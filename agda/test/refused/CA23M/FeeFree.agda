{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M: with the fee, two twos make five and not four.
-- expect: UnequalTerms
-- because: 1 != 0
module CA23M.FeeFree where

open import Kics.Base
open import CA23M.Direct

accepted : payments 4 4 2 6 ≡ (1 , 1) ∷ (3 , 0) ∷ []
accepted = refl

wrong : payments 4 4 2 6 ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []
wrong = refl
