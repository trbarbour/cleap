{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24G, closed cases with results written by hand. With a coin worth 1 the price neither
-- rises nor falls along the line, and what a cut leaves can have a hole. The searches here are
-- generated ones: CA23N's `adding`, x + y = t, and CA11H's `change`, x + 2 y = t.
module CA24G.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (outcome; answers; cut; exhausted)
open import CA11H.Workload using (tied) renaming (result to change)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (request)
open import CA23N.Query using () renaming (result to adding)
open import CA24G.Runs
open import CA24G.Price
open import CA24G.Change

prices : (Nat × Nat → Nat) → List (Nat × Nat) → List Nat
prices f []       = []
prices f (v ∷ vs) = f v ∷ prices f vs

------------------------------------------------------------------------
-- The two-unit coin

-- 4 with four ones and two coins: the prices rise, and each unit of fuel adds to the end.
rises : (line 1 4 4 2 ≡ (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) × (prices (price 4 2) (line 1 4 4 2) ≡ 3 ∷ 5 ∷ 5 ∷ [])
rises = refl , refl

by-fuel : (change tied 4 4 2 2 ≡ outcome [] cut) × ((change tied 4 4 2 3 ≡ outcome ((4 , 0) ∷ []) cut)
        × ((change tied 4 4 2 4 ≡ outcome ((4 , 0) ∷ []) cut) × ((change tied 4 4 2 5 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut)
        × (change tied 4 4 2 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted))))
by-fuel = refl , refl , refl , refl , refl

-- Nothing to pay, no solution, and what a cut has lost
edges : (change tied 0 1 1 2 ≡ outcome ((0 , 0) ∷ []) exhausted) × ((change tied 3 0 2 2 ≡ outcome [] exhausted)
      × (lost 4 4 2 3 ≡ (2 , 1) ∷ (0 , 2) ∷ []))
edges = refl , refl , refl

-- A coin worth 3, in CA13D's model. No generated query with such a coin has landed.
three : (line 2 6 6 2 ≡ (6 , 0) ∷ (3 , 1) ∷ (0 , 2) ∷ []) × ((prices (price 6 2) (line 2 6 6 2) ≡ 3 ∷ 6 ∷ 7 ∷ [])
      × (answers (request 2 6 6 2 6) ≡ (6 , 0) ∷ (3 , 1) ∷ []))
three = refl , refl , refl

------------------------------------------------------------------------
-- The coin worth 1: 2 with up to two of each. The middle solution is the dearest.

up-and-down : (line 0 2 2 2 ≡ (2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []) × (prices (price 2 2) (line 0 2 2 2) ≡ 3 ∷ 4 ∷ 3 ∷ [])
up-and-down = refl , refl

-- The generated search finds the first and the last one, and not the one between them.
hole : (adding 2 2 2 3 ≡ outcome ((2 , 0) ∷ (0 , 2) ∷ []) cut) × (adding 2 2 2 4 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []) exhausted)
hole = refl , refl

private
  last middle : Nat × Nat
  last   = 0 , 2
  middle = 1 , 1

  nothing-else : last ∷ [] ≡ [] → ⊥
  nothing-else ()

  tail : List (Nat × Nat) → List (Nat × Nat)
  tail []       = []
  tail (v ∷ vs) = vs

-- So none of the three statements holds for every coin,
not-rising : ((t b c : Nat) → Rises (price b c) (line 0 t b c)) → ⊥
not-rising h = fst (snd (h 2 2 2)) last (inl refl)

not-falling : ((t b c : Nat) → Falls (price b c) (line 0 t b c)) → ⊥
not-falling h = fst (h 2 2 2) middle (inl refl)

-- and the answers of the generated search are neither the front nor the end of the line.
not-front : ((t b c fuel : Nat) → answers (adding t b c fuel) ≡ front (within (price b c) fuel) (line 0 t b c)) → ⊥
not-front h = nothing-else (cong tail (h 2 2 2 3))

not-end : ((t b c fuel : Nat) → answers (adding t b c fuel) ≡ end (within (price b c) fuel) (line 0 t b c)) → ⊥
not-end h = apart (cong tail (h 2 2 2 3))
  where
  apart : last ∷ [] ≡ middle ∷ last ∷ [] → ⊥
  apart ()

-- What does hold for this coin is the choice by price, one by one.
still-sifted : answers (adding 2 2 2 3) ≡ sift (within (price 2 2) 3) (line 0 2 2 2)
still-sifted = refl

-- The same numbers with a coin worth 2 pass.
neighbour : answers (change tied 2 2 2 3) ≡ front (within (price 2 2) 3) (line 1 2 2 2)
neighbour = refl
