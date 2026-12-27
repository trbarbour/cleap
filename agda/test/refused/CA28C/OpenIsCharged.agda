{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C: the count of open keys is claimed to be what is left to pay, after a value was
-- selected. After a decision to go on it is.
-- expect: UnequalTerms
-- because: 1 != 0
module CA28C.OpenIsCharged where

open import Kics.Base
open import Kics.Examples using (upToᴸ)
open import Search.Programs using (numᴸ)
open import CA18B.Hints using (keysᴺ)
open import CA22L.Cost using (price)
open import CA28C.Controls using (k₀)
open import CA28C.Price

accepted : price (keysᴺ (upToᴸ k₀ (numᴸ 2))) ((k₀ , true) ∷ []) ≡ remaining ((k₀ , true) ∷ []) (ladder 2 k₀)
accepted = refl

wrong : price (keysᴺ (upToᴸ k₀ (numᴸ 2))) ((k₀ , false) ∷ []) ≡ remaining ((k₀ , false) ∷ []) (ladder 2 k₀)
wrong = refl
