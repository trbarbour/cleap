{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25D, the part that runs. How many assignments of the caller win a block of draws, before
-- any of its draws is paid? CA13H's store says which positions are free, and what the others are
-- in terms of older ones. Each free position doubles the number of solutions. No solution is made.
-- A stopped split has no such number, and keeps the bounds of CA23F. There is no proof here.
module CA25D.Direct where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (Decisions ; ID ; decided ; status)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Guards)
open import CA15A.Solve using (store)
open import CA19B.Told using (told)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20D.Account using (account ; told-by)
open import CA21E.Fates using (two^)
open import CA23F.Interval using (Bounds ; _to_ ; _⊕_ ; exactly ; Report ; report ; all-rows ; per-row)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. One block

-- The positions of a store that have no definition
free : (n : Nat) → Store n → Nat
free zero    σ             = zero
free (suc n) (σ , nothing) = suc (free n σ)
free (suc n) (σ , just _)  = free n σ

-- `nothing`: the conditions contradict each other, which isn't the same as no free position.
classes-in : (n : Nat) → Maybe (Store n) → Maybe Nat
classes-in n nothing  = nothing
classes-in n (just σ) = just (free n σ)

-- The store learns of earlier decisions and of repeated keys, as in CA19B.
classes : (n : Nat) → Decisions → Keys n → Guards n → Maybe Nat
classes n δ ks gs = classes-in n (store n (told n δ ks ++ gs))

power : Maybe Nat → Nat
power nothing  = 0
power (just c) = two^ c

solutions : (n : Nat) → Decisions → Keys n → Guards n → Nat
solutions n δ ks gs = power (classes n δ ks gs)

module _ (m : Nat) (ws : Keys m) where

  -- Each solution, times the ways to fill the requested keys that the block doesn't draw
  winners : (n : Nat) → Decisions → Keys n → Guards n → Nat
  winners n δ ks gs = solutions n δ ks gs * per-row m ws n δ ks

------------------------------------------------------------------------
-- 2. A plan. Fuel is for its splits only.

  interval  : Nat → Decisions → Plan A → Bounds
  intervalC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → Bounds
  interval f δ (block n ks gs _) = exactly (winners n δ ks gs)
  interval f δ (split i p q)     = intervalC (decided i δ) f δ i p q
  intervalC (just false) f       δ i p q = interval f δ p
  intervalC (just true)  f       δ i p q = interval f δ q
  intervalC nothing      zero    δ i p q = 0 to all-rows m ws δ
  intervalC nothing      (suc f) δ i p q = interval f ((i , false) ∷ δ) p ⊕ interval f ((i , true) ∷ δ) q

  -- The status is that of the bounded search. It isn't read off the numbers.
  reported : Nat → Decisions → Plan A → Report
  reported f δ p = report (interval f δ p) (status (told-by (account f δ [] p)))

------------------------------------------------------------------------
-- 3. How often the solver is started: once for each block that is reached

starts  : Nat → Decisions → Plan A → Nat
startsC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → Nat
starts f δ (block _ _ _ _) = 1
starts f δ (split i p q)   = startsC (decided i δ) f δ i p q
startsC (just false) f       δ i p q = starts f δ p
startsC (just true)  f       δ i p q = starts f δ q
startsC nothing      zero    δ i p q = 0
startsC nothing      (suc f) δ i p q = starts f ((i , false) ∷ δ) p + starts f ((i , true) ∷ δ) q
