{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S: a session has to keep the new runs. With those of the opening the second grant
-- would send (9 , 2) again.
-- expect: UnequalTerms
-- because: 9 != 6
module CA27S.StaleSplit where

open import Kics.Base
open import CA26S.Line using (Found; prepare)
open import CA27S.State

line-24 : Found
line-24 = prepare 1 2 24 12 12

accepted : delivery up line-24 (holding 12 12 15 line-24) (holding 12 12 16 line-24) ≡ three ([] , []) ([] , (6 , 4) ∷ []) ([] , [])
accepted = refl

wrong : delivery up line-24 (holding 12 12 13 line-24) (holding 12 12 16 line-24) ≡ three ([] , []) ([] , (6 , 4) ∷ []) ([] , [])
wrong = refl
