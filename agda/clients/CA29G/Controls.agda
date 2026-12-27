{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29G, closed cases with results written by hand, and two wrong ways to replay.
module CA29G.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits ; bit ; var ; _≐_ ; _≠_ ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Assign using (assigned ; fate ; row-decisions)
open import CA20C.Controls using (x ; y ; z ; row ; xyz)
open import CA20C.Ends using (End ; won ; lost ; halted)
open import CA25F.Select using (Won)
open import CA27P.Blocks using (chosen)
open import CA27P.Controls using (always ; first ; second ; two-keys ; turns ; uneven)
open import CA29G.Route

private variable
  A : Set

numbered : (Nat → Maybe A) → Nat → List (Maybe A)
numbered at n = go n 0
  where
  go : Nat → Nat → List (Maybe _)
  go zero    k = []
  go (suc n) k = at k ∷ go n (suc k)

------------------------------------------------------------------------
-- 1. By hand. The plan splits on y, and the request has x first. So the route has y first.

in-turn : numbered (routed-row 2 (x , y , tt) [] 2 turns) 5
  ≡ just (two-keys false false , (y , false) ∷ (x , false) ∷ [] , 1) ∷ just (two-keys false true , (y , true) ∷ (x , false) ∷ [] , 2)
  ∷ just (two-keys true false , (y , false) ∷ (x , true) ∷ [] , 1) ∷ just (two-keys true true , (y , true) ∷ (x , true) ∷ [] , 2) ∷ nothing ∷ []
in-turn = refl

-- CA27P's three blocks: one path draws y and x and leaves z out, so two rows have the same route.
of-three-blocks : numbered (routed-row 3 xyz [] 3 uneven) 6
  ≡ just (row false false true , (y , false) ∷ (z , true) ∷ (x , false) ∷ [] , 1) ∷ just (row false true true , (y , true) ∷ (x , false) ∷ (z , true) ∷ [] , 2)
  ∷ just (row true false false , (y , false) ∷ (z , false) ∷ (x , true) ∷ [] , 1) ∷ just (row true true false , (y , true) ∷ (x , true) ∷ [] , 3)
  ∷ just (row true true true , (y , true) ∷ (x , true) ∷ [] , 3) ∷ nothing ∷ []
of-three-blocks = refl

-- Two units of fuel stop the path that needs three. Its row isn't numbered, and the others move up.
stopped : numbered (routed-row 3 xyz [] 2 uneven) 3
  ≡ just (row true true false , (y , true) ∷ (x , true) ∷ [] , 3) ∷ just (row true true true , (y , true) ∷ (x , true) ∷ [] , 3) ∷ nothing ∷ []
stopped = refl

-- With y decided before, it is on no route, and two units are enough again.
decided-before : numbered (routed-row 3 xyz ((y , true) ∷ []) 2 uneven) 4
  ≡ just (row false true true , (x , false) ∷ (z , true) ∷ [] , 2) ∷ just (row true true false , (x , true) ∷ [] , 3) ∷ just (row true true true , (x , true) ∷ [] , 3) ∷ nothing ∷ []
decided-before = refl

-- Two blocks return the same value. Only the route tells them apart.
equal-values : Plan Nat
equal-values = split y (block 0 tt [] (always 7)) (block 1 (x , tt) [] (always 7))

different-routes : numbered (routed-row 2 (x , y , tt) [] 2 equal-values) 3
  ≡ just (two-keys false false , (y , false) ∷ [] , 7) ∷ just (two-keys false true , (y , true) ∷ (x , false) ∷ [] , 7) ∷ just (two-keys true false , (y , false) ∷ [] , 7) ∷ []
different-routes = refl

-- A split that is stopped before its first draw, and no row at all
stopped-at-once : numbered (routed-row 2 (x , y , tt) [] 0 equal-values) 1 ≡ nothing ∷ []
stopped-at-once = refl

-- The request leaves x out. The replay takes it as false, as CA25F's list of successes does.
uncovered : numbered (routed-row 1 (y , tt) [] 2 turns) 3 ≡ just ((false , tt) , (y , false) ∷ (x , false) ∷ [] , 1) ∷ just ((true , tt) , (y , true) ∷ (x , false) ∷ [] , 2) ∷ nothing ∷ []
uncovered = refl

------------------------------------------------------------------------
-- 2. Wrong on purpose

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- The row is taken as decided before the search. Then no draw is open, nothing is paid, and
  -- the route is empty.
  free : Bits m → End A
  free ρ = fate (assigned m ws δ ρ) f (row-decisions m ws ρ ++ δ) (tree p)

  -- The earlier decisions are forgotten. Then their keys are on the route, and are paid for.
  forgotten : Bits m → End A
  forgotten ρ = fate (assigned m ws δ ρ) f [] (tree p)

not-free : free 2 (x , y , tt) [] 2 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) [] 2 equal-values (two-keys false true) → ⊥
not-free ()

-- It even returns a value for a row whose own path was stopped.
free-stopped : (free 2 (x , y , tt) [] 0 equal-values (two-keys false true) ≡ ([] , won 7)) × (replayed 2 (x , y , tt) [] 0 equal-values (two-keys false true) ≡ ([] , halted))
free-stopped = refl , refl

-- If the row was in fact decided before, nothing changes.
free-neighbour : free 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 2 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 2 equal-values (two-keys false true)
free-neighbour = refl

not-forgotten : forgotten 2 (x , y , tt) ((y , true) ∷ []) 1 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) ((y , true) ∷ []) 1 equal-values (two-keys false true) → ⊥
not-forgotten ()

forgotten-neighbour : forgotten 2 (x , y , tt) [] 2 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) [] 2 equal-values (two-keys false true)
forgotten-neighbour = refl
