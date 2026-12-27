{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P: only the last row is wrong, (0 , 4) in place of (0 , 3). The faster comparison
-- finds it as CA27L's does.
-- expect: UnequalTerms
-- because: nothing != just whole
module CA29P.LastRowForged where

open import Kics.Base
open import CA24H.Even using (Paid; whole)
open import CA29P.Recognise

accepted : which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) ≡ just whole
accepted = refl

wrong : which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 4) ∷ []) ≡ just whole
wrong = refl
