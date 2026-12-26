{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24F: with little fuel the first page begins later in the line.
-- expect: UnequalTerms
-- because: 44 != 0
module CA24F.FirstPage where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA23M.Client using (reply)
open import CA24F.Jump

accepted : jumped 0 1 121 120 60 100 ≡ reply ((44 , 38) ∷ []) cut
accepted = refl

wrong : jumped 0 1 121 120 60 100 ≡ reply ((0 , 60) ∷ []) cut
wrong = refl
