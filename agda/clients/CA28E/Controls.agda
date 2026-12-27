{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28E, closed cases with results written by hand, and wrong cursors refuted.
module CA28E.Controls where

open import Kics.Base
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; val)
open import CA14C.Program using (Keys ; Bits ; Guards ; var ; _≐_ ; _≠_ ; map)
open import CA15A.Translate using (row)
open import CA20C.Controls using (x ; y ; z) renaming (row to three)
open import CA22G.Exact using (mapped)
open import CA26F.Block
open import CA26F.Controls using (first ; second ; unlike ; unlike-solved ; twice-solved ; must ; long-solved ; ends-of)
open import CA26F.Digits using (with-bit)
open import CA28E.Cursor

-- Pages of these lengths, from a number on
from : (m : Nat) → Maybe (Store m) → Nat → List Nat → List (List (Bits m))
from m s k ns = pages m s ns (open-at m s k)

------------------------------------------------------------------------
-- 1. A sign change: y must differ from x, and z is free. Lengths 1, 0, 2, 5 and 1

in-pages : from 3 unlike-solved 0 (1 ∷ 0 ∷ 2 ∷ 5 ∷ 1 ∷ [])
  ≡ (three false true false ∷ []) ∷ [] ∷ (three false true true ∷ three true false false ∷ []) ∷ (three true false true ∷ []) ∷ [] ∷ []
in-pages = refl

-- Two sign changes in a row: y differs from x, and z from y. One free digit moves all three keys.
chained : Maybe (Store 3)
chained = solutions 3 (x , y , z , tt) [] 3 (z , y , x , tt) (var first ≠ var second ∷ var second ≠ var (inr second) ∷ [])

chain-pages : from 3 chained 0 (1 ∷ 1 ∷ 1 ∷ []) ≡ (three false true false ∷ []) ∷ (three true false true ∷ []) ∷ [] ∷ []
chain-pages = refl

-- x is requested twice, and y must be the same. The copies follow.
twice-pages : from 4 twice-solved 1 (2 ∷ 2 ∷ []) ≡ ((false , false , false , true , tt) ∷ (true , true , true , false , tt) ∷ []) ∷ ((true , true , true , true , tt) ∷ []) ∷ []
twice-pages = refl

------------------------------------------------------------------------
-- 2. No solution, one solution, and a start past the end

impossible : from 1 (solutions 1 (x , tt) [] 1 (x , tt) (must false)) 0 (2 ∷ 1 ∷ []) ≡ [] ∷ [] ∷ []
impossible = refl

-- No free digit: the only row, and then none
no-digit : from 1 (solutions 1 (x , tt) [] 1 (x , tt) (must true)) 0 (1 ∷ 1 ∷ []) ≡ ((true , tt) ∷ []) ∷ [] ∷ []
no-digit = refl

nothing-asked : from 0 (solutions 0 tt [] 0 tt []) 0 (1 ∷ 1 ∷ []) ≡ (tt ∷ []) ∷ [] ∷ []
nothing-asked = refl

beyond : (from 3 unlike-solved 4 (1 ∷ 1 ∷ []) ≡ [] ∷ [] ∷ []) × (from 3 unlike-solved 1000 (3 ∷ []) ≡ [] ∷ [])
beyond = refl , refl

------------------------------------------------------------------------
-- 3. A carry across all digits. 65 keys, the last one the complement of the first, 64 digits.
-- From 2^63 - 1 one step turns all of them. The step after the last row has nothing to give.

all-turn : map (map (ends-of 64)) (from 65 long-solved 9223372036854775807 (1 ∷ 1 ∷ [])) ≡ ((false , true) ∷ []) ∷ ((true , false) ∷ []) ∷ []
all-turn = refl

last-one : map (map (ends-of 64)) (from 65 long-solved 18446744073709551615 (1 ∷ 1 ∷ [])) ≡ ((true , false) ∷ []) ∷ [] ∷ []
last-one = refl

------------------------------------------------------------------------
-- 4. Wrong on purpose

-- A key that copies an older one keeps its bit. This is right as long as the older one doesn't move.
stale : (n : Nat) → Store n → Val n → Maybe (Val n)
stale zero    σ             ρ           = nothing
stale (suc n) (σ , nothing) (ρ , false) = just (ρ , true)
stale (suc n) (σ , nothing) (ρ , true)  = with-bit false (stale n σ ρ)
stale (suc n) (σ , just h)  (ρ , b)     = with-bit b (stale n σ ρ)

-- After the last row the digits begin again at 0. This is right before the end.
round : (n : Nat) → Store n → Val n → Val n
round-turn : Bool → (n : Nat) → Store n → Val n → Val (suc n)
round zero    σ             ρ       = tt
round (suc n) (σ , nothing) (ρ , b) = round-turn b n σ ρ
round (suc n) (σ , just h)  (ρ , _) = round n σ ρ , val n (round n σ ρ) h
round-turn false n σ ρ = ρ , true
round-turn true  n σ ρ = round n σ ρ , false

-- The row after the one with the number `k`
after-by : ((m : Nat) → Store m → Val m → Maybe (Val m)) → (m : Nat) → Maybe (Store m) → Nat → Maybe (Bits m)
after-by step m nothing  k = nothing
after-by step m (just σ) k = row-shown m (go (open-at m (just σ) k))
  where
  go : Cursor m → Cursor m
  go nothing  = nothing
  go (just ρ) = step m σ ρ

round-step : (m : Nat) → Store m → Val m → Maybe (Val m)
round-step m σ ρ = just (round m σ ρ)

not-stale : after-by stale 3 unlike-solved 1 ≡ row-of 3 unlike-solved 2 → ⊥
not-stale ()

stale-neighbour : after-by stale 3 unlike-solved 0 ≡ row-of 3 unlike-solved 1
stale-neighbour = refl

not-round : after-by round-step 3 unlike-solved 3 ≡ row-of 3 unlike-solved 4 → ⊥
not-round ()

round-neighbour : after-by round-step 3 unlike-solved 2 ≡ row-of 3 unlike-solved 3
round-neighbour = refl

right : (after-by next 3 unlike-solved 1 ≡ row-of 3 unlike-solved 2) × (after-by next 3 unlike-solved 3 ≡ row-of 3 unlike-solved 4)
right = refl , refl
