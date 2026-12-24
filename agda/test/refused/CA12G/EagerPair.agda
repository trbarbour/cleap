{-# OPTIONS --safe --cubical-compatible #-}

-- To observe the whole pair isn't what a match does first.
-- expect: UnequalTerms
-- because: ret 1 != fail of type
module CA12G.EagerPair where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA11G.Boundary using (forceᴾ)
open import CA12G.Programs

control : observeNat (neitherOfHollowᴸ []) ≡ (forceᴾ (hollowᴸ p₀) >>=ᵀ λ _ → ret 1)
control = refl

wrong : observeNat (neitherOfHollowᴸ []) ≡ (observePair (hollowᴸ p₀) >>=ᵀ λ _ → ret 1)
wrong = refl
