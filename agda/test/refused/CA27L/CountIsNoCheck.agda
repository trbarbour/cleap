{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27L: two rows are not yet the slice of two rows.
-- expect: UnequalTerms
-- because: nothing != just ends
module CA27L.CountIsNoCheck where

open import Kics.Base
open import CA24H.Even using (ends)
open import CA27L.Insert

accepted : recognise 3 4 4 ((3 , 0) ∷ (0 , 3) ∷ []) ≡ just ends
accepted = refl

wrong : recognise 3 4 4 ((2 , 1) ∷ (1 , 2) ∷ []) ≡ just ends
wrong = refl
