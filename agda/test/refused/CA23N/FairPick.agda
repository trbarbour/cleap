{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N: the middle pair is a fair choice for target 2, and there is none for 1.
-- expect: UnequalTerms
-- because: 0 != 1
module CA23N.FairPick where

open import Kics.Base
open import CA23N.Line
open import CA23N.Choice

Fair : (t : Nat) → Set
Fair t = Σ (Nat × Nat) λ v → (v ∈ answers-of t t t (t + t)) × (swap v ≡ v)

accepted : Fair 2
accepted = (1 , 1) , inr (inl refl) , refl

wrong : Fair 1
wrong = (1 , 0) , inl refl , refl
