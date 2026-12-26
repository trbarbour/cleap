{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M: the most twos come first, as the guard asks for them first.
-- expect: UnequalTerms
-- because: 0 != 4
module CA23M.OnesFirst where

open import Kics.Base
open import CA23M.Direct

accepted : payments 5 4 2 6 ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []
accepted = refl

wrong : payments 5 4 2 6 ≡ (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []
wrong = refl
