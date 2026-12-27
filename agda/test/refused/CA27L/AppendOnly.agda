{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27L: with equal coefficients the new rows don't go behind the old ones.
-- expect: UnequalTerms
-- because: 0 != 2
module CA27L.AppendOnly where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA23N.Query using (result)

second : List (Nat × Nat) → Nat
second (_ ∷ (x , _) ∷ _) = x
second _                 = 9

accepted : second (answers (result 3 4 1 3) ++ (2 , 1) ∷ []) ≡ second (answers (result 3 4 1 4))
accepted = refl

wrong : second (answers (result 3 4 4 6) ++ (2 , 1) ∷ (1 , 2) ∷ []) ≡ second (answers (result 3 4 4 7))
wrong = refl
