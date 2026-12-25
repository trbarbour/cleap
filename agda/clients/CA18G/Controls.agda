{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18G, closed cases with results written by hand. The search is CA17C's, and its
-- theorems cover every finite tree. Here the seed is the shape and not the tree.
module CA18G.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym)
open import Kics.Runtime
open import CA17C.Agreement
open import CA17C.Switch
import CA17C.Controls as Landed
open import CA18G.Workloads

-- For any shape, threshold, first limit and number of rounds
rounds-agree : (θ θ′ n m : Nat) (x : Shape) → rounds sustained [] θ (suc m) (start sustained [] n x) ≡ rounds sustained [] θ′ (suc m) (start sustained [] n x)
rounds-agree θ θ′ n m x = trans (same-as-keeping sustained [] x θ n m) (sym (same-as-keeping sustained [] x θ′ n m))

------------------------------------------------------------------------
-- 1. CA17C's four chains of six choices, as they landed, and as a member of this family

landed-kept  : work Landed.itself [] 4 9 (start Landed.itself [] 0 Landed.wide) ≡ 55
landed-kept = refl
landed-again : work Landed.itself [] 3 9 (start Landed.itself [] 0 Landed.wide) ≡ 217
landed-again = refl

four : Shape
four = shape 0 2 6 true

transitions : Nat → Nat
transitions θ = work sustained [] θ 9 (start sustained [] 0 four)

-- Just below the width, at it and above it, and with the threshold 0
four-chains : (transitions 3 ≡ 217) × (transitions 4 ≡ 55) × (transitions 5 ≡ 55) × (transitions 0 ≡ 221)
four-chains = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Every answer has its tail's number, in the order of the tree. With an answer on the
-- last tail only, the outcome says so and the search ends in the same way.

silent : Nat → List (Outcome Nat) → List (Outcome Nat)
silent zero    os = os
silent (suc n) os = outcome [] cut ∷ silent n os

last-tail : Shape
last-tail = shape 1 2 3 false

every-tail : Shape
every-tail = shape 1 2 3 true

labelled : (θ : Nat) → Shape → List (Outcome Nat)
labelled θ x = rounds sustained [] θ 7 (start sustained [] 0 x)

on-every : (labelled 3 every-tail ≡ silent 6 (outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted ∷ [])) × (labelled 4 every-tail ≡ silent 6 (outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted ∷ []))
on-every = refl , refl

on-last : (labelled 3 last-tail ≡ silent 6 (outcome (3 ∷ []) exhausted ∷ [])) × (labelled 4 last-tail ≡ silent 6 (outcome (3 ∷ []) exhausted ∷ []))
on-last = refl , refl

------------------------------------------------------------------------
-- 3. A narrow chain: one choice waits, so the threshold 1 is never crossed.

narrow : Shape
narrow = shape 2 0 4 true

one-waits : (work sustained [] 1 7 (start sustained [] 0 narrow) ≡ 13) × (work sustained [] 0 7 (start sustained [] 0 narrow) ≡ 49)
one-waits = refl , refl
