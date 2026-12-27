{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R, closed cases, computed by Agda.
module CA29R.Controls where

open import Kics.Base
open import CA15E.Prune using (at-most)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA19F.Queries using (wider-offer; area-offer)
open import CA20F.Use using (all-draws)
open import CA25A.Controls using (given)
open import CA25A.Queries using (late-offer; early-offer)
open import CA27O.Controls using (four; three)
open import CA28B.Controls using (ends; at-the-limit; limits)
open import CA28B.Search using (scan)
open import CA29R.Search
open import CA29R.Use

-- The answers with the two limits, and the budgets that are tried up to the one from the heights
seen : Keys → Nat → Route → Loss × Loss × List Nat
seen c m r = doubled heights c all-draws m r , doubled announced c all-draws m r , budgets heights c all-draws m r

------------------------------------------------------------------------
-- 1. The search alone. `lost-from j` knows below j only.

lost-from : Nat → Nat → Bool
lost-from zero    k = false
lost-from (suc j) k = at-most k j

found : (j limit : Nat) → Loss × List Nat
found j limit = double (lost-from j) limit , tried (lost-from j) limit

-- An early, a middle and a late loss, one at the limit, and none. The limit is 40.
early-loss : found 1 40 ≡ (from 1 , 1 ∷ [])
early-loss = refl
middle-loss : found 13 40 ≡ (from 13 , 1 ∷ 2 ∷ 4 ∷ 8 ∷ 16 ∷ 12 ∷ 14 ∷ 13 ∷ [])
middle-loss = refl
-- Between 32 and 40 it asks nothing about 48 and nothing about 40 again.
late-loss : found 39 40 ≡ (from 39 , 1 ∷ 2 ∷ 4 ∷ 8 ∷ 16 ∷ 32 ∷ 40 ∷ 36 ∷ 38 ∷ 39 ∷ [])
late-loss = refl
last-loss : found 40 40 ≡ (from 40 , 1 ∷ 2 ∷ 4 ∷ 8 ∷ 16 ∷ 32 ∷ 40 ∷ 36 ∷ 38 ∷ 39 ∷ [])
last-loss = refl
no-loss : found 41 40 ≡ (never , 1 ∷ 2 ∷ 4 ∷ 8 ∷ 16 ∷ 32 ∷ 40 ∷ [])
no-loss = refl

-- With a limit of 0 nothing is tried, and with 1 only that.
zero-limit : found 1 0 ≡ (never , [])
zero-limit = refl
limit-one : (found 1 1 ≡ (from 1 , 1 ∷ [])) × (found 2 1 ≡ (never , 1 ∷ []))
limit-one = refl , refl

------------------------------------------------------------------------
-- 2. Queries

-- Fuel for all keys: no loss
never-lost : seen draws 3 ends ≡ (never , never , 1 ∷ 2 ∷ 4 ∷ [])
never-lost = refl

-- Less fuel. The first loss depends on the solver's keys (CA28B).
by-keys : (seen draws 1 ends ≡ (from 3 , from 3 , 1 ∷ 2 ∷ 4 ∷ 3 ∷ [])) × (seen the-sum 1 ends ≡ (from 2 , from 2 , 1 ∷ 2 ∷ []))
        × (seen with-first 1 ends ≡ (from 3 , from 3 , 1 ∷ 2 ∷ 4 ∷ 3 ∷ []))
by-keys = refl , refl , refl

-- Lost at the longest announcement, which is 1
boundary : seen draws 1 at-the-limit ≡ (from 1 , from 1 , 1 ∷ [])
boundary = refl

-- No fuel, so nothing is announced: the lower limit is 0, and no budget is tried up to it.
nothing-announced : Route
nothing-announced = route wider-offer [] (four 0 0 0 0)
zero-bound : (limits draws 0 nothing-announced ≡ (0 , 2)) × (doubled announced draws all-draws 0 nothing-announced ≡ never)
           × (budgets announced draws all-draws 0 nothing-announced ≡ [])
zero-bound = refl , refl , refl

-- Without a package there is no solver.
no-package : seen draws 2 (route area-offer [] (three 1 1 1)) ≡ (never , never , [])
no-package = refl

------------------------------------------------------------------------
-- 3. The premise. Here 3 is lost and 4 isn't, which no solver budget does (CA27C). The search
-- goes past it, and asking one after the other doesn't.

comes-back : Nat → Bool
comes-back 3 = false
comes-back k = true

goes-past : (double comes-back 8 ≡ never) × (scan comes-back 8 ≡ from 3)
goes-past = refl , refl
