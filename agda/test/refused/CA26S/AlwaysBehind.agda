{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S: with equal coins the new answer comes between the two old ones.
-- expect: UnequalTerms
-- because: 1 != 0
module CA26S.AlwaysBehind where

open import Kics.Base
open import CA26S.Line

accepted : listed 2 2 4 (prepare 0 0 2 2 2) ≡ (2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []
accepted = refl

wrong : listed 2 2 4 (prepare 0 0 2 2 2) ≡ (2 , 0) ∷ (0 , 2) ∷ (1 , 1) ∷ []
wrong = refl
