{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24G: with x + y = 2 a cut can lose the solution in the middle and keep both ends.
-- expect: UnequalTerms
-- because: 0 != 1
module CA24G.MiddleLost where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA23N.Query using (result)

accepted : answers (result 2 2 2 3) ≡ (2 , 0) ∷ (0 , 2) ∷ []
accepted = refl

wrong : answers (result 2 2 2 3) ≡ (2 , 0) ∷ (1 , 1) ∷ []
wrong = refl
