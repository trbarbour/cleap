{-# OPTIONS --safe --cubical-compatible #-}

-- A match forces its scrutinee to the first constructor. The generated observer of
-- numbers forces more, and here that is a failure.
-- expect: UnequalTerms
-- because: ret zero != fail
module CA11G.WholeObserver where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples using (zeroTestᴸ)
open import CA11G.Match using (force)

control : observeNat (zeroTestᴸ []) ≡ (force (sucᴸ failᴺ) >>=ᵀ λ { nothing → ret 1 ; (just _) → ret 0 })
control = refl

wrong : observeNat (zeroTestᴸ []) ≡ (observeNat (sucᴸ failᴺ) >>=ᵀ λ { zero → ret 1 ; (suc _) → ret 0 })
wrong = refl
