{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25E, the part that runs: CA22I's walk along a bounded search, with one number more at
-- each end. CA22I asks for each paid prefix of a stopped block whether a row of the block still
-- fits. Each "yes" is also a sure winner, and stands for all ways to fill the requested keys that
-- the block doesn't draw. So the same answers give a lower number. There is no proof here.
module CA25E.Prefixes where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; decided ; Status)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends-status)
open import CA22I.Bounds using (Marked ; most ; weight ; if-true ; later ; checked)
open import CA23F.Interval using (Bounds ; _to_ ; per-row)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The walk

-- With each end: how many assignments one solution of its block stands for. A split that is
-- stopped has no block yet, so a "yes" says nothing there.
Weighted : Set → Set
Weighted A = Marked A × Maybe Nat

onward : ID → Bool → Weighted A → Weighted A
onward i b (x , w) = later i b x , w

-- What a caller gets (section 3)
record Estimate : Set where
  constructor estimate
  field
    bounds   : Bounds
    prefixes : Nat
    state    : Status
open Estimate public

module _ (m : Nat) (ws : Keys m) where

  walk  : Nat → Decisions → Plan A → List (Weighted A)
  walkC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → List (Weighted A)
  walk f δ (block n ks gs g) = map (_, just (per-row m ws n δ ks)) (checked f δ (block n ks gs g))
  walk f δ (split i p q)     = walkC (decided i δ) f δ i p q
  walkC (just false) f       δ i p q = walk f δ p
  walkC (just true)  f       δ i p q = walk f δ q
  walkC nothing      zero    δ i p q = ((true , [] , halted) , nothing) ∷ []
  walkC nothing      (suc f) δ i p q = map (onward i false) (walk f ((i , false) ∷ δ) p) ++ map (onward i true) (walk f ((i , true) ∷ δ) q)

------------------------------------------------------------------------
-- 2. The numbers. The third argument of `sure` is the weight of the end itself.

  witnessed : Bool → Maybe Nat → Nat
  witnessed b (just w) = if-true b w
  witnessed b nothing  = 0

  sure : Kind A → Bool → Maybe Nat → Nat → Nat
  sure (won _) b w n = n
  sure lost    b w n = 0
  sure halted  b w n = witnessed b w

  lower : Decisions → List (Weighted A) → Nat
  lower δ []                   = 0
  lower δ (((b , e) , w) ∷ xs) = sure (snd e) b w (weight m ws δ e) + lower δ xs

  -- CA22I's upper number
  upper : Decisions → List (Weighted A) → Nat
  upper δ xs = most m ws δ (map fst xs)

  -- The prefixes with a "yes", in blocks only
  stopped-yes : Kind A → Bool → Maybe Nat → Nat
  stopped-yes halted b (just _) = if-true b 1
  stopped-yes _      b _        = 0

  feasible-prefixes : List (Weighted A) → Nat
  feasible-prefixes []                   = 0
  feasible-prefixes (((b , e) , w) ∷ xs) = stopped-yes (snd e) b w + feasible-prefixes xs

------------------------------------------------------------------------
-- 3. For a caller

  -- The list is an argument, so that compiled code makes it once.
  read : Decisions → List (Weighted A) → Estimate
  read δ xs = estimate (lower δ xs to upper δ xs) (feasible-prefixes xs) (ends-status (map snd (map fst xs)))

  interval : Nat → Decisions → Plan A → Bounds
  interval f δ p = lower δ (walk f δ p) to upper δ (walk f δ p)

  estimated : Nat → Decisions → Plan A → Estimate
  estimated f δ p = read δ (walk f δ p)
