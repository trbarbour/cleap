{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q: two answers change places.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA29Q.OrderForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA19F.Queries using (change-offer)
open import CA27B.Controls using (three)
open import CA29Q.Proposal

accepted : ask 9 9 change-offer [] (three 2 2 1) ≡ outcome ((2 , 0) ∷ (0 , 1) ∷ []) exhausted
accepted = refl

refused : ask 9 9 change-offer [] (three 2 2 1) ≡ outcome ((0 , 1) ∷ (2 , 0) ∷ []) exhausted
refused = refl
