{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22G, the part that runs: the k-th successful completion in CA20C's path order, and
-- the number of a successful row. One pass over the ends of the search: a lost or halted
-- end is skipped, and a successful one is stepped over in one comparison. No list of rows
-- is made. No proof is here.
module CA22G.Success where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Word using (length ; open-keys ; shut ; consistent)
open import CA18D.Keyed using (assign ; values)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Assign using (assigned)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Numbers and rows of bits, `false` first and the first bit slowest

-- The powers of two from 2^n down to 1, made once for a block
top : List Nat → Nat
top []      = 0
top (s ∷ _) = s

rest : List Nat → List Nat
rest []       = []
rest (_ ∷ ss) = ss

ladder : Nat → List Nat
ladder zero    = 1 ∷ []
ladder (suc n) = grow (ladder n)
  where
  grow : List Nat → List Nat
  grow ss = top ss * 2 ∷ ss

bits  : (n : Nat) → List Nat → Nat → Bits n
digit : Bool → (n : Nat) → List Nat → Nat → Bits (suc n)
bits zero    ss k = tt
bits (suc n) ss k = digit (k < top (rest ss)) n (rest ss) k
digit true  n ss k = false , bits n ss k
digit false n ss k = true , bits n ss (k - top ss)

number : (n : Nat) → List Nat → Bits n → Nat
number zero    ss _           = 0
number (suc n) ss (false , σ) = number n (rest ss) σ
number (suc n) ss (true , σ)  = top (rest ss) + number n (rest ss) σ

------------------------------------------------------------------------
-- 2. One path: its open requested keys get the bits, and each position its key's bit

open-at : (m : Nat) → Keys m → Decisions → List ID
open-at m ws ε = open-keys m (shut ε) ws

row-at : (m : Nat) → Keys m → Decisions → List ID → List Nat → Nat → Bits m
row-at m ws ε os ss k = values m (ε ++ assign os (bits (length os) ss k)) ws

read : (ID → Bool) → (os : List ID) → Bits (length os)
read α []       = tt
read α (i ∷ os) = α i , read α os

row-number : (m : Nat) → Keys m → List ID → List Nat → Bits m → Nat
row-number m ws os ss ρ = number (length os) ss (read (assigned m ws [] ρ) os)

------------------------------------------------------------------------
-- 3. All paths. A success is a row, its route, the number of its answer and the result.

Success : Nat → Set → Set
Success m A = Bits m × (Route × (Nat × A))

pick   : (m : Nat) → Keys m → Decisions → Nat → List (End A) → Nat → Maybe (Success m A)
at-win : (m : Nat) → Keys m → Decisions → Nat → Route → A → List (End A) → List ID → List Nat → Nat → Maybe (Success m A)
choose : Bool → (m : Nat) → Keys m → Decisions → Nat → Route → A → List (End A) → List ID → List Nat → Nat → Maybe (Success m A)
pick m ws δ n []                  k = nothing
pick m ws δ n ((r , won v) ∷ es)  k = at-win m ws δ n r v es (open-at m ws (follow δ r)) (ladder (length (open-at m ws (follow δ r)))) k
pick m ws δ n ((r , lost) ∷ es)   k = pick m ws δ n es k
pick m ws δ n ((r , halted) ∷ es) k = pick m ws δ n es k
at-win m ws δ n r v es os ss k = choose (k < top ss) m ws δ n r v es os ss k
choose true  m ws δ n r v es os ss k = just (row-at m ws (follow δ r) os ss k , r , n , v)
choose false m ws δ n r v es os ss k = pick m ws δ (suc n) es (k - top ss)

more-by : Nat → Maybe Nat → Maybe Nat
more-by s (just k) = just (s + k)
more-by s nothing  = nothing

seek   : (m : Nat) → Keys m → Decisions → List (End A) → Bits m → Maybe Nat
seek-in : Bool → (m : Nat) → Keys m → Decisions → List (End A) → List ID → Bits m → Maybe Nat
seek m ws δ []                  ρ = nothing
seek m ws δ ((r , won _) ∷ es)  ρ = seek-in (consistent m (follow δ r) ws ρ) m ws δ es (open-at m ws (follow δ r)) ρ
seek m ws δ ((r , lost) ∷ es)   ρ = seek m ws δ es ρ
seek m ws δ ((r , halted) ∷ es) ρ = seek m ws δ es ρ
seek-in true  m ws δ es os ρ = just (row-number m ws os (ladder (length os)) ρ)
seek-in false m ws δ es os ρ = more-by (top (ladder (length os))) (seek m ws δ es ρ)

-- What a caller uses. Answers are numbered from 0, in the runtime's order.
selected : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Success m A)
selected m ws f δ t = pick m ws δ 0 (ends f δ t)

ranked : (m : Nat) → Keys m → Nat → Decisions → Tree A → Bits m → Maybe Nat
ranked m ws f δ t = seek m ws δ (ends f δ t)
