{-# OPTIONS --safe --cubical-compatible #-}

-- Two draws in one step at one place. Regions that hold the same choice aren't apart.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA13E.TwoDrawsAtOnePlace where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (siblings; below-left)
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

-- The step's own part `coin + coin`, with each coin at a place of its own, and with both at one.
two-coins : (p : Supply → Supply) → ((s : Supply) → Apart (below (left s)) (below (p s))) → (s : Supply)
          → Tr* ∅ (∅ ▸ nat ▸ nat) (ε ▹ call coinᴱ ε ▹ call coinᴱ ε) (λ _ → (tt , coinᴸ (left (left s))) , coinᴸ (left (p s))) _
two-coins p apart s = _▹ᵗ_ {apart = λ { i (inl ()) ; i (inr a) b → apart s i a b }}
  (_▹ᵗ_ {apart = λ i ()} εᵗ (call⁺ (left s) (no-args⁺ (right (left s))) (coinᵗ (left (left s)))))
  (call⁺ (p s) (no-args⁺ (right (p s))) (coinᵗ (left (p s))))

accepted : (s : Supply) → _
accepted = two-coins (λ s → left (right s)) λ s i a b → siblings s a (below-left (right s) b)

refused : (s : Supply) → _
refused = two-coins left λ s i a b → siblings s a b
