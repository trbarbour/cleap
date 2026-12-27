{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29A, small cases. test/refused/CA29A has the two calls that Agda refuses.
module CA29A.Controls where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples using (upToᴱ; +ᴱ; upToᴸ)
open import Kics.Types using (observePair)
open import Link.Derive using (derive)
open import Link.Places using (Translates; TranslatesFor)
open import Link.Spine using (ε⁺; _▹⁺_; call-of)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import Search.Sources using (numᴱ)
open import Search.UpTo using (numᵗ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Workload using (changeᴸ; minusᴱ; settledᴱ; tied) renaming (program to change-program)
open import CA11H.Linked using (minusᵗ; settledᵗ)
open import CA19F.Queries using (wider; widerᴸ; widerᴱ; R-wider)
open import CA29A.Clients

------------------------------------------------------------------------
-- The rule makes the very program that CA11H runs, for all numbers and supplies.

same-program : (t b c : Nat) (s : Supply) → Change.program t b c s ≡ change-program tied t b c s
same-program t b c s = refl

------------------------------------------------------------------------
-- The order of the three numbers. `bundle` has its bound first and then its target:
-- x + 1 + 2 y + 3 z = t, y up to x, and the answer is (x + y , z).

in-order : search 9 [] (bundle-tree 2 4 1) ≡ outcome ((2 , 0) ∷ (0 , 1) ∷ []) exhausted
in-order = refl

swapped : search 9 [] (bundle-tree 4 2 1) ≡ outcome ((1 , 0) ∷ []) exhausted
swapped = refl

------------------------------------------------------------------------
-- The supply. Here the bound for the ones is drawn itself, 1 or 0, and 2 has to be paid. No
-- ones and one two are an answer for each bound. If the bound is drawn at the place of the
-- callee's first draw, the two are one choice, and one of the answers has gone.

drawn-bound : Supply → Tree (Nat × Nat)
drawn-bound place = observePair (changeᴸ (left []) (numᴸ 2) (upToᴸ place (numᴸ 1)) (numᴸ 1))

own-place : search 9 [] (drawn-bound (left (right (right [])))) ≡ outcome ((0 , 1) ∷ (0 , 1) ∷ []) exhausted
own-place = refl

shared-place : search 9 [] (drawn-bound (left (left (left [])))) ≡ outcome ((0 , 1) ∷ []) exhausted
shared-place = refl

------------------------------------------------------------------------
-- Another number of arguments needs no new rule. Four numerals, for CA19F's `wider`:

widerᵗ : TranslatesFor R-wider wider
widerᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-wider wider

four : (t u b c : Nat) → Translates {∅} {nat ⊗ nat} (call widerᴱ (ε ▹ numᴱ t ▹ numᴱ u ▹ numᴱ b ▹ numᴱ c)) (λ s → widerᴸ (left s) (numᴸ t) (numᴸ u) (numᴸ b) (numᴸ c))
four t u b c s = call-of s (ε⁺ ▹⁺ numᵗ t _ ▹⁺ numᵗ u _ ▹⁺ numᵗ b _ ▹⁺ numᵗ c _) widerᵗ
