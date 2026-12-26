{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O: the same payments, with the most ones first. The search has the most twos
-- first. An equation between the lists has to keep this order.
-- expect: UnequalTerms
-- because: 0 != 4
module CA21O.OnesFirst where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA21O.Source using (result)

accepted : result 5 4 2 6 ≡ outcome ((0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []) exhausted
accepted = refl

wrong : result 5 4 2 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted
wrong = refl
