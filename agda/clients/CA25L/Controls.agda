{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L, closed cases with results written by hand, and refuted stronger claims. The
-- worths are e + 1 and m + 1: `request₂ 1 2` has coins of 2 and 3.
module CA25L.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (outcome; answers; cut; exhausted; _≤_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (request)
open import CA24G.Price using (price)
open import CA24G.Runs using (Rises; Falls; within; front; end)
open import CA25L.Draws
open import CA25L.Enumerate

prices : (b c : Nat) → List (Nat × Nat) → List Nat
prices b c []       = []
prices b c (v ∷ vs) = price b c v ∷ prices b c vs

-- 12 with coins of 2 and 3
small-coin-first : (line₂ 1 2 12 6 4 ≡ (6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []) × ((prices 6 4 (line₂ 1 2 12 6 4) ≡ 5 ∷ 7 ∷ 7 ∷ [])
                 × ((request₂ 1 2 12 6 4 6 ≡ outcome ((6 , 0) ∷ []) cut) × (request₂ 1 2 12 6 4 10 ≡ outcome ((6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []) exhausted)))
small-coin-first = refl , refl , refl , refl

-- The same, with the coin of 3 drawn first: a cut leaves the end.
large-coin-first : (line₂ 2 1 12 4 6 ≡ (4 , 0) ∷ (2 , 3) ∷ (0 , 6) ∷ []) × ((prices 4 6 (line₂ 2 1 12 4 6) ≡ 7 ∷ 7 ∷ 5 ∷ [])
                 × (request₂ 2 1 12 4 6 6 ≡ outcome ((0 , 6) ∷ []) cut))
large-coin-first = refl , refl , refl

-- 4 and 6 have the divisor 2: one step takes 3 coins of 4 and gives 2 of 6.
divisor : (Coins.period 3 5 ≡ 2) × ((Coins.gain 3 5 ≡ 2) × ((line₂ 3 5 24 9 9 ≡ (6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []) × (line₂ 3 5 25 9 9 ≡ [])))
divisor = refl , refl , refl , refl

-- One is a multiple of the other.
multiple : (line₂ 1 5 14 9 9 ≡ (7 , 0) ∷ (4 , 1) ∷ (1 , 2) ∷ []) × (line₂ 5 1 14 9 9 ≡ (2 , 1) ∷ (1 , 4) ∷ (0 , 7) ∷ [])
multiple = refl , refl

-- Nothing owed, no solution, one that the bounds take away, a bound that cuts the line at each side
edges : (line₂ 1 2 0 5 5 ≡ (0 , 0) ∷ []) × ((line₂ 1 2 1 5 5 ≡ []) × ((line₂ 1 2 12 6 0 ≡ (6 , 0) ∷ []) × ((line₂ 1 2 12 5 3 ≡ (3 , 2) ∷ []) × (line₂ 1 2 12 2 3 ≡ []))))
edges = refl , refl , refl , refl , refl

-- Large numbers cost a few steps.
far : line₂ 6 10 1000003 1000000 100 ≡ (142856 , 1) ∷ (142845 , 8) ∷ (142834 , 15) ∷ (142823 , 22) ∷ (142812 , 29) ∷ (142801 , 36) ∷ (142790 , 43)
    ∷ (142779 , 50) ∷ (142768 , 57) ∷ (142757 , 64) ∷ (142746 , 71) ∷ (142735 , 78) ∷ (142724 , 85) ∷ (142713 , 92) ∷ (142702 , 99) ∷ []
far = refl

------------------------------------------------------------------------
-- 1. The price needn't rise strictly: 9 with coins of 2 and 3 costs 4 at both solutions.

tie : (line₂ 1 2 9 3 3 ≡ (3 , 1) ∷ (0 , 3) ∷ []) × (prices 3 3 (line₂ 1 2 9 3 3) ≡ 4 ∷ 4 ∷ [])
tie = refl , refl

not-strict : ((e m t b c : Nat) → suc e ≤ m → (v w : Nat × Nat) → Solves₂ e m t b c v → Solves₂ e m t b c w → suc (fst w) ≤ fst v → suc (price b c v) ≤ price b c w) → ⊥
not-strict h = h 1 2 9 3 3 tt (3 , 1) (0 , 3) (tt , tt , refl) (tt , tt , refl) tt

-- One solution further inside it does.
strict-inside : prices 6 4 (line₂ 1 2 15 6 4) ≡ 5 ∷ 6 ∷ []
strict-inside = refl

-- 2. With equal worths it neither rises nor falls: 4 with two coins of 2 each.

equal-hole : (line₂ 1 1 4 2 2 ≡ (2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []) × ((prices 2 2 (line₂ 1 1 4 2 2) ≡ 3 ∷ 4 ∷ 3 ∷ []) × (request₂ 1 1 4 2 2 3 ≡ outcome ((2 , 0) ∷ (0 , 2) ∷ []) cut))
equal-hole = refl , refl , refl

private
  last middle : Nat × Nat
  last   = 0 , 2
  middle = 1 , 1

not-rising : ((e t b c : Nat) → Rises (price b c) (line₂ e e t b c)) → ⊥
not-rising h = fst (snd (h 1 4 2 2)) last (inl refl)

not-falling : ((e t b c : Nat) → Falls (price b c) (line₂ e e t b c)) → ⊥
not-falling h = fst (h 1 4 2 2) middle (inl refl)

equal-odd : line₂ 1 1 5 9 9 ≡ []
equal-odd = refl

-- 3. The front is wrong if the larger coin is drawn first.

front-wrong : ((e m t b c fuel : Nat) → answers (request₂ e m t b c fuel) ≡ front (within (price b c) fuel) (line₂ e m t b c)) → ⊥
front-wrong h = none (h 2 1 12 4 6 6)
  where
  none : (0 , 6) ∷ [] ≡ [] → ⊥
  none ()

front-same : answers (request₂ 1 2 12 6 4 6) ≡ front (within (price 6 4) 6) (line₂ 1 2 12 6 4)
front-same = refl
