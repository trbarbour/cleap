{-# OPTIONS --safe --cubical-compatible #-}

-- A match may not leave its pair out, not even if the arm reads neither field.
-- expect: UnequalTerms
-- because: Σ (Env ∅ × Env (∅ ▸ nat))
module CA12G.LeftOut where

open import Kics.Base
open import Meaning.Demand
open import CA12G.Source
open import CA12G.Programs

control : tt ⊢ noPairᴱ of-pair neitherᴮ ⇓ᴾ? (tt , ⊥ᵖ)
control = inl refl

wrong : tt ⊢ noPairᴱ of-pair neitherᴮ ⇓ᴾ (tt , sucᵖ zeroᵖ)
wrong = (tt , none) , inl refl , _ , (_ , inr refl , refl) , refl , refl
