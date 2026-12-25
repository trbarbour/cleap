{-# OPTIONS --safe --cubical-compatible #-}

-- A step has one way to its call. The other field of the pair is a part that it passes by.
-- expect: UnequalTerms
-- because: Step
module CA13E.TwoCalls where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples hiding (one)
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Link.Places
open import Translated using (+ᵗ; coinᵗ; weighᵗ)
open import CA13E.Beside
open import CA13E.Step
open import CA13E.Equations
open import CA13E.Programs
open import CA13E.Applied

accepted : Step {Γ = ∅ ▸ nat ▸ nat} here (nat ⊗ nat) (pairᵉ (var here) (var here)) _ (L ∷ L ∷ [])
accepted = in-first recursive (λ s → var⁺ s here)

refused : Step {Γ = ∅ ▸ nat ▸ nat} here (nat ⊗ nat) (pairᵉ (var here) (var here)) _ (L ∷ L ∷ [])
refused = in-first recursive recursive
