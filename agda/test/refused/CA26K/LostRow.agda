{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26K: the number received is right only if nothing was lost before it. A client that
-- holds the second row and not the first has received one row, and not a first part.
-- expect: UnequalTerms
-- because: 2 != 4
module CA26K.LostRow where

open import Kics.Base
open import CA26K.Remember using (Received)

accepted : Received 4 4 2 5 ((4 , 0) ∷ [])
accepted = (2 , 1) ∷ (0 , 2) ∷ [] , refl

wrong : Received 4 4 2 5 ((2 , 1) ∷ [])
wrong = (2 , 1) ∷ (0 , 2) ∷ [] , refl
