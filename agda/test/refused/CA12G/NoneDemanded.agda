{-# OPTIONS --safe --cubical-compatible #-}

-- An arm that reads neither field demands the constructor, and not nothing.
-- expect: UnequalTerms
-- because: pairᵖ (nothingOf nat) (nothingOf nat) != none of type
module CA12G.NoneDemanded where

open import Kics.Base
open import Meaning.Demand
open import CA12G.Source
open import CA12G.Programs

Constant : Part (nat ⊗ nat) → Set
Constant v = (tt , pairᵖ zeroᵖ zeroᵖ) ⊢ var here of-pair neitherᴮ ⇓ᴾ ((tt , v) , sucᵖ zeroᵖ)

control : Constant (pairᵖ ⊥ᵖ ⊥ᵖ)
control = _ , (_ , inl refl , refl) , _ , (_ , inr refl , refl) , refl , refl

wrong : Constant none
wrong = _ , (_ , inl refl , refl) , _ , (_ , inr refl , refl) , refl , refl
