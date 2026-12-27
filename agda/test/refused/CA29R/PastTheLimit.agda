{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R: the last step of the climb goes to the limit, and not to the next power of two.
-- expect: UnequalTerms
-- because: 5 != 8
module CA29R.PastTheLimit where

open import Kics.Base
open import CA29R.Controls using (found)
open import CA29R.Use

accepted : found 9 5 ≡ (never , 1 ∷ 2 ∷ 4 ∷ 5 ∷ [])
accepted = refl

wrong : found 9 5 ≡ (never , 1 ∷ 2 ∷ 4 ∷ 8 ∷ [])
wrong = refl
