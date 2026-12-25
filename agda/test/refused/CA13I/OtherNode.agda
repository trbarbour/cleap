{-# OPTIONS --safe --cubical-compatible #-}

-- A cell belongs to its node: the two leaves can't be exchanged, though neither has a key.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA13I.OtherNode where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys
open import CA13I.Replay
open import CA13I.Cache
open import CA13I.Controls

kept : (v : Nat) → Entry (ret v) []
kept v = entry 0 [] (outcome (v ∷ []) exhausted) λ _ _ → refl

accepted : Cache (leaf 0 ∷ leaf 1 ∷ [])
accepted = cell [] (λ _ → tt) (kept 0 ∷ []) , cell [] (λ _ → tt) (kept 1 ∷ []) , tt

refused : Cache (leaf 0 ∷ leaf 1 ∷ [])
refused = cell [] (λ _ → tt) (kept 1 ∷ []) , cell [] (λ _ → tt) (kept 0 ∷ []) , tt
