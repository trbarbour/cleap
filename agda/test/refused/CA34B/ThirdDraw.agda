{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: `redrawn` taken for a program with two draws. Its evidence has a third one.
-- expect: UnequalTerms
-- because: != [] of type List Site
module CA34B.ThirdDraw where

open import Kics.Base
open import Kics.Runtime
open import CA11H.Linked using (changeᵗ; redrawnᵗ)
open import CA34B.Derived using (numbers)
open import CA34B.Sites

accepted : (s : Supply) (t b c : Nat) → Σ Site λ σ → Σ Site λ τ → sites (changeᵗ s) (numbers t b c) ≡ σ ∷ τ ∷ []
accepted s t b c = _ , _ , refl

refused : (s : Supply) (t b c : Nat) → Σ Site λ σ → Σ Site λ τ → sites (redrawnᵗ s) (numbers t b c) ≡ σ ∷ τ ∷ []
refused s t b c = _ , _ , refl
