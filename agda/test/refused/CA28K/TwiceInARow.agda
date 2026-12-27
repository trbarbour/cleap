{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K: (4 , 0) is an answer, but not the one with number 1. A check without the number
-- would take it in the place of (2 , 1).
-- expect: UnequalTerms
-- because: false != true
module CA28K.TwiceInARow where

open import Kics.Base
open import CA28K.Check

accepted : checks 0 4 4 2 5 0 ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) ≡ true
accepted = refl

wrong : checks 0 4 4 2 5 0 ((4 , 0) ∷ (4 , 0) ∷ (0 , 2) ∷ []) ≡ true
wrong = refl
