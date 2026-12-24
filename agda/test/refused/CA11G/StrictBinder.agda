{-# OPTIONS --safe --cubical-compatible #-}

-- A binder that the selected arm doesn't use isn't run. To run it first would lose
-- the answer, since it fails.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA11G.StrictBinder where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA11G.Match using (force)
open import CA11G.Programs using (halfUsedᴸ)

control : Derivation [] (observeNat (halfUsedᴸ [])) 0
control = inl refl

wrong : Derivation [] (force failᴺ >>=ᵀ λ _ → observeNat (halfUsedᴸ [])) 0
wrong = inl refl
