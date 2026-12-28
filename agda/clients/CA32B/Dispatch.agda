{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B, the part that runs: the connector problem of CA31A.Charge, whose charge q arrives
-- at run time. The charges 0, 1 and 2 go to the fixed offers of CA31A.Stock, which have a
-- package. Any other goes the ordinary way. `Charges` proves that callers see no difference.
module CA32B.Dispatch where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (numᴸ)
open import CA19F.Certified using (tree)
open import CA31A.Stock
open import CA31A.Charge using (charged-offer; ask-charged)

------------------------------------------------------------------------
-- 1. The program with the variable charge, and its ordinary search after decisions

variable-tree : (t b c q : Nat) → Tree (Nat × Nat)
variable-tree t b c q = tree charged-offer start (numbers t b c , numᴸ q)

ordinary-after : (t b c q fuel : Nat) → Decisions → Outcome (Nat × Nat)
ordinary-after t b c q fuel δ = search fuel δ (variable-tree t b c q)

------------------------------------------------------------------------
-- 2. The dispatch. It looks at the charge and at nothing else.

module _ (k t b c : Nat) where

  ask-any : (q fuel : Nat) → Outcome (Nat × Nat)
  ask-any 0 fuel = ask-fit k t b c fuel
  ask-any 1 fuel = ask-joined k t b c fuel
  ask-any 2 fuel = ask-heavy k t b c fuel
  ask-any q fuel = ask-charged t b c q fuel

  ask-any-after : (q fuel : Nat) → Decisions → Outcome (Nat × Nat)
  ask-any-after 0 fuel = fit-after k t b c fuel
  ask-any-after 1 fuel = joined-after k t b c fuel
  ask-any-after 2 fuel = heavy-after k t b c fuel
  ask-any-after q fuel = ordinary-after t b c q fuel

------------------------------------------------------------------------
-- 3. The places of the two draws, for a caller that has decisions. The n-th question of a draw
-- has the n-th key of its list. They are the same in all four programs.

for-x for-y : Supply
for-x = left (left (left []))
for-y = left (left (right (left [])))

keys : Supply → Nat → List ID
keys s zero    = []
keys s (suc m) = ident s ∷ keys (left (right s)) m
