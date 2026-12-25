{-# OPTIONS --safe --cubical-compatible #-}

-- The theorem on meanings asks that different variables stay apart. Two sent to one don't.
-- expect: UnequalTerms
-- because: the expression s has type
module CA16E.VariablesMerged where

open import Kics.Base
open import Meaning.Demand
open import Meaning.Answers using (⟦_⟧)
open import CA16E.Rename
open import CA16E.Interpret
open import CA16E.Mistaken using (Two; merged)

control : (e : Exp Two nat) (ρ : Env (Two ▸ nat)) → mapᴸ (moved there) (⟦ rename there e ⟧ ρ) ≡ ⟦ e ⟧ (pull there ρ)
control = renamed there λ x y s → s

refused : (e : Exp Two nat) (ρ : Env (∅ ▸ nat)) → mapᴸ (moved merged) (⟦ rename merged e ⟧ ρ) ≡ ⟦ e ⟧ (pull merged ρ)
refused = renamed merged λ x y s → s
