{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A: a provider that always stops at once, for any source expression, and one
-- expression to ask it about. No search is imported, unlike in CA10A.Controls.
module CA11A.Empty where

open import Kics.Base
open import Kics.Runtime using (outcome; cut)
open import Meaning.Demand
open import CA10A.Answers
open import CA10A.Consumer

-- A choice between zero and zero, drawn once and used twice: the pair of zeros, twice.
twice : Exp ∅ (nat ⊗ nat)
twice = bindᵉ (zeroᵉ ⁇ᵉ zeroᵉ) (pairᵉ (var here) (var here))

empty-cut : {τ : Ty} (e : Exp ∅ τ) → Answers {τ} e (outcome [] cut)
empty-cut e = record { founded = λ () ; once = λ () ; all = λ () ; agrees = λ () }

nothing-yet : {τ : Ty} (e : Exp ∅ τ) → Provided {τ} e
nothing-yet e = provided _ (empty-cut e)
