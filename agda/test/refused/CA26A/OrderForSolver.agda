{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26A: the order is claimed not to matter for the solver either. It does, because an
-- impossible guard is announced about the first key of the solver's list.
-- expect: UnequalTerms
-- because: Verdict.unknown
module CA26A.OrderForSolver where

open import Kics.Base
open import CA20F.Judge using (Verdict; it-is)
open import CA26A.Controls

accepted : Walk.by-either (walk-with (x₀ ∷ y₀ ∷ x₁ ∷ []) 2 at-behind) ≡ Walk.by-either (walk-with (x₀ ∷ x₁ ∷ y₀ ∷ []) 2 at-behind)
accepted = refl

wrong : Walk.by-either (walk-with (y₀ ∷ x₀ ∷ x₁ ∷ []) 2 at-behind) ≡ Walk.by-either (walk-with (x₀ ∷ x₁ ∷ y₀ ∷ []) 2 at-behind)
wrong = refl
