{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29G, the part that runs: the route of the k-th successful row of a plan. CA27P's
-- blocks give the row for the number, without a search. Then the original plan is followed
-- under that one assignment, from the decisions and the fuel that the search starts with. A
-- draw of an open key is on the route and costs one unit, and an earlier decision doesn't.
-- The other paths of the plan are never made. No proof is here.
module CA29G.Route where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Assign using (assigned ; fate)
open import CA20C.Ends using (End ; won ; lost ; halted)
open import CA25F.Select using (Won)
open import CA27P.Blocks using (blocks-of ; solved-blocks ; chosen)
open import CA27P.Merge using (Solved ; Weighed)

private variable
  A : Set

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- The end of the row's own path
  replayed : Bits m → End A
  replayed ρ = fate (assigned m ws δ ρ) f δ (tree p)

  with-end : Bits m → End A → Maybe (Won m A)
  with-end ρ (r , won v)  = just (ρ , r , v)
  with-end ρ (r , lost)   = nothing
  with-end ρ (r , halted) = nothing

  with-route : {X : Set} → Maybe (Bits m × X) → Maybe (Won m A)
  with-route nothing        = nothing
  with-route (just (ρ , _)) = with-end ρ (replayed ρ)

  -- Solve once, then ask for as many numbers as wanted.
  solved : List (Solved m (Weighed (Bits m → A)))
  solved = solved-blocks m (blocks-of m ws δ f p)

  routed : List (Solved m (Weighed (Bits m → A))) → Nat → Maybe (Won m A)
  routed bs k = with-route (chosen m bs k)

-- The row, its route, and the result, which the plan makes from the block and its bits
routed-row : (m : Nat) → Keys m → Decisions → Nat → Plan A → Nat → Maybe (Won m A)
routed-row m ws δ f p = routed m ws δ f p (solved m ws δ f p)
