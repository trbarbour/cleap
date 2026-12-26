{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24G: with the ones first the price rises, so a cut keeps the solution with the most
-- ones, and not the one with the most coins.
-- expect: UnequalTerms
-- because: 4 != 0
module CA24G.FirstDear where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA11H.Workload using (tied; result)

accepted : answers (result tied 4 4 2 3) ≡ (4 , 0) ∷ []
accepted = refl

wrong : answers (result tied 4 4 2 3) ≡ (0 , 2) ∷ []
wrong = refl
