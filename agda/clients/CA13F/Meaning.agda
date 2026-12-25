{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F: what the handwritten terms mean, for every target and bounds. A handwritten
-- term could be wrong too. These statements mention two bounds and an equation alone, so
-- they check the hand. CA11H proved them of the generated terms, which Reified shows to be
-- the same syntax; a difference there makes this module fail as well.
module CA13F.Meaning where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import Kics.Runtime using (_≤_)
open import Meaning.Demand
open import Search.Sources using (numᴱ)
open import CA11H.Exact using (change-yields; redrawn-yields)
open import CA13F.Spec

-- `query` at three numbers
at : Exp Three (nat ⊗ nat) → (t b c : Nat) → Exp ∅ (nat ⊗ nat)
at query t b c = call query (ε ▹ numᴱ t ▹ numᴱ b ▹ numᴱ c)

change-means : (t b c x y : Nat)
  → _yields_ {nat ⊗ nat} (at change t b c) (x , y) ≅ (x ≤ b) × (y ≤ c) × ((x + (y + y)) ≡ t)
change-means = change-yields

-- Some number g within the bound of x pays with y. x itself is any number within it.
redrawn-means : (t b c x y : Nat)
  → _yields_ {nat ⊗ nat} (at redrawn t b c) (x , y) ≅ (x ≤ b) × Σ Nat λ g → (g ≤ b) × (y ≤ c) × ((g + (y + y)) ≡ t)
redrawn-means = redrawn-yields
