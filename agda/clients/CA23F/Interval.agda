{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23F, the part that runs: two bounds on how many assignments to the requested keys win
-- in the end, read off CA20D's account of a bounded search. A stopped block is one item there,
-- however much of it is paid, and it gets one question: does any row pass? No path of a partly
-- paid block is followed. No proof is here.
module CA23F.Interval where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime
open import CA14C.Program using (Keys ; Bits ; Guards ; map)
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; block ; split ; Route)
open import CA20D.Account
open import CA21E.Fates using (two^)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Weights

-- The decisions after a block. Only which keys are decided is used, so each bit is `false`.
fill : (n : Nat) → Decisions → Keys n → Decisions
fill zero    δ _        = δ
fill (suc n) δ (i , is) = fill n ((i , false) ∷ δ) is

module _ (m : Nat) (ws : Keys m) where

  -- The assignments that agree with some decisions
  all-rows : Decisions → Nat
  all-rows δ = two^ (need m δ ws)

  -- Those that one solution of a block stands for
  per-row : (n : Nat) → Decisions → Keys n → Nat
  per-row n δ ks = all-rows (fill n δ ks)

------------------------------------------------------------------------
-- 2. CA20D's account, with a number beside each item: what one solution of its block counts.
-- A split that is stopped has no block yet, and gets 0.

  Tagged : Set → Set
  Tagged A = List (Item A × Nat)

  tagged  : Nat → Decisions → Route → Plan A → Tagged A
  taggedC : Maybe Bool → Nat → Decisions → Route → ID → Plan A → Plan A → Tagged A
  tagged f δ π (block n ks gs g) = map (_, per-row n δ ks) (settle (left-to-pay (need n δ ks) f) δ π n ks gs g)
  tagged f δ π (split i p q)     = taggedC (decided i δ) f δ π i p q
  taggedC (just false) f       δ π i p q = tagged f δ (π ▹ (i , false)) p
  taggedC (just true)  f       δ π i p q = tagged f δ (π ▹ (i , true)) q
  taggedC nothing      zero    δ π i p q = (wait (held δ π (unsplit i p q)) , 0) ∷ []
  taggedC nothing      (suc f) δ π i p q = tagged f ((i , false) ∷ δ) (π ▹ (i , false)) p ++ tagged f ((i , true) ∷ δ) (π ▹ (i , true)) q

------------------------------------------------------------------------
-- 3. The two bounds of an item

record Bounds : Set where
  constructor _to_
  field
    least most : Nat
open Bounds public
infix 5 _to_

infixr 6 _⊕_
_⊕_ : Bounds → Bounds → Bounds
(a to b) ⊕ (c to d) = (a + c) to (b + d)

exactly : Nat → Bounds
exactly k = k to k

-- Only the first cell of the list is asked for.
if-some : {X : Set} → List X → Bounds → Bounds
if-some []      b = 0 to 0
if-some (_ ∷ _) b = b

-- The status is the account's own, and isn't read off the numbers.
record Report : Set where
  constructor report
  field
    bounds : Bounds
    state  : Status
open Report public

module _ (m : Nat) (ws : Keys m) where

  waits : Nat → Decisions → Work A → Bounds
  waits w δ (unsplit i p q)    = 0 to all-rows m ws δ
  waits w δ (part n ks gs g _) = if-some (solved n δ ks gs) (w to all-rows m ws δ)

  bounds-of : Item A × Nat → Bounds
  bounds-of (have xs , w)          = exactly (size xs * w)
  bounds-of (wait (held δ π u) , w) = waits w δ u

  sum : List (Item A × Nat) → Bounds
  sum []       = 0 to 0
  sum (x ∷ xs) = bounds-of x ⊕ sum xs

  interval : Nat → Decisions → Plan A → Bounds
  interval f δ p = sum (tagged m ws f δ [] p)

  reported : Nat → Decisions → Plan A → Report
  reported f δ p = of (tagged m ws f δ [] p)
    where
    of : List (Item _ × Nat) → Report
    of xs = report (sum xs) (status (told-by (map fst xs)))

------------------------------------------------------------------------
-- 4. The questions that are asked besides the search's own work

asked-by : Item A → Nat
asked-by (have _)                          = 0
asked-by (wait (held _ _ (unsplit _ _ _)))  = 0
asked-by (wait (held _ _ (part _ _ _ _ _))) = 1

asked : Account A → Nat
asked []       = 0
asked (i ∷ is) = asked-by i + asked is
