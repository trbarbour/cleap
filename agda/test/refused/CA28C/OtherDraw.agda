{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C: the draw's price is claimed for a pair whose second number reads the hidden key.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA28C.OtherDraw where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Search.Programs using (numᴸ)
open import CA28C.Controls using (k₀; both-read)

accepted : status (search 0 ((k₀ , false) ∷ []) (observeNat (upToᴸ k₀ (numᴸ 2)))) ≡ exhausted
accepted = refl

wrong : status (search 0 ((k₀ , false) ∷ []) both-read) ≡ exhausted
wrong = refl
