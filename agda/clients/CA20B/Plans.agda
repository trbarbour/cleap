{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20B, the plans that are run. The key of a split is its place, so no two on one way are
-- the same. Making a plan and running it are apart: these functions know no fuel and no decision.
module CA20B.Plans where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19B.Plan

one-bit : ID → Plan Nat
one-bit i = block 1 (i , tt) [] λ ρ → number (fst ρ)
  where
  number : Bool → Nat
  number true  = 1
  number false = 0

always : Nat → Plan Nat
always v = block 0 tt [] λ _ → v

-- Every bit decides what comes next, d times, and then one more is drawn.
full : Nat → ID → Plan Nat
full zero    i = one-bit i
full (suc d) i = split i (full d (false ∷ i)) (full d (true ∷ i))

-- After `false` it is over, and after `true` it goes on.
stem : Nat → ID → Plan Nat
stem zero    i = one-bit i
stem (suc d) i = split i (always 2) (stem d (true ∷ i))

-- A short side, and a side with 2^d blocks
lopsided : Nat → Plan Nat
lopsided d = split [] (always 7) (full d (true ∷ []))
