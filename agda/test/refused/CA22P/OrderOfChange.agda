{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P: the guard asks for the twos first, so the page starts with the most twos.
-- CA11H's query starts with the most ones.
-- expect: UnequalTerms
-- because: 0 != 4
module CA22P.OrderOfChange where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA21M.Client using (reply)
open import CA22P.Client

accepted : with-fee 0 1 5 4 2 99 6 ≡ reply ((0 , 2) ∷ []) exhausted
accepted = refl

wrong : with-fee 0 1 5 4 2 99 6 ≡ reply ((4 , 0) ∷ []) exhausted
wrong = refl
