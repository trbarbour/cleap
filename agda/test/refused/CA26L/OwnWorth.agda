{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26L: the second coin is worth 3 and not 2, so two of each make 10.
-- expect: UnequalTerms
-- because: 10 != 8
module CA26L.OwnWorth where

open import Kics.Base
open import CA26L.Right using (Pays)

accepted : Pays 10 3 3 (2 , 2)
accepted = tt , tt , refl

wrong : Pays 8 3 3 (2 , 2)
wrong = tt , tt , refl
