{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L, what computes: all x and y with x (e + 1) + y (m + 1) = t, x up to b and y up
-- to c, with the most x first. From one solution to the next, x falls by the same number
-- each time. It is found by at most m + 1 tests, and so is the first solution. After that
-- there is one step for each solution.
module CA25L.Enumerate where

open import Kics.Base
open import CA13D.Arithmetic using (_-_; _*_; _≤ᵇ_; choose; smaller; quotient)

module Coins (e m : Nat) where

  -- Is k coins of the first kind a number of coins of the second?
  exact : Nat → Bool
  exact k = (k * suc e) ≤ᵇ (quotient (k * suc e) m * suc m)

  -- The least such k above 0, less 1. For k = m + 1 it is known.
  least-from : (n k : Nat) → Nat
  least-from zero    k = k
  least-from (suc n) k = choose (exact (suc k)) k (least-from n (suc k))

  period : Nat
  period = least-from m 0

  -- What one step is worth in coins of the second kind
  gain : Nat
  gain = quotient (suc period * suc e) m

  module Target (t b c : Nat) where

    -- How many of the second kind go with u of the first, and whether that makes t
    others : Nat → Nat
    others u = quotient (t - u * suc e) m

    makes : Nat → Bool
    makes u = t ≤ᵇ (u * suc e + others u * suc m)

    top : Nat
    top = smaller b (quotient t e)

    -- The first u that makes t, among n + 1 numbers from u down
    look : (n u : Nat) → Maybe Nat
    look-on : Bool → (n u : Nat) → Maybe Nat
    look n u = look-on (makes u) n u
    look-on true  n       u       = just u
    look-on false zero    u       = nothing
    look-on false (suc n) zero    = nothing
    look-on false (suc n) (suc u) = look n u

    -- One solution after the other. The first number bounds the steps and is never reached.
    go   : (n x y : Nat) → List (Nat × Nat)
    more-of : Bool → (n x y : Nat) → List (Nat × Nat)
    go n x y = choose (y ≤ᵇ c) ((x , y) ∷ more-of (suc period ≤ᵇ x) n x y) []
    more-of false n       x y = []
    more-of true  zero    x y = []
    more-of true  (suc n) x y = go n (x - suc period) (y + gain)

    from-first : Maybe Nat → List (Nat × Nat)
    from-first nothing  = []
    from-first (just x) = go x x (others x)

    solutions₂ : List (Nat × Nat)
    solutions₂ = from-first (look period top)

line₂ : (e m t b c : Nat) → List (Nat × Nat)
line₂ e m t b c = Coins.Target.solutions₂ e m t b c
