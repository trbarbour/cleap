{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30H, closed cases with results written by hand, and two wrong ways to share.
module CA30H.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Assign using (assigned)
open import CA20C.Controls using (x ; y ; z ; row ; xyz)
open import CA20C.Ends using (End ; won ; lost ; halted)
open import CA25F.Select using (Won)
open import CA27P.Controls using (two-keys ; turns ; uneven)
open import CA29G.Controls using (equal-values ; free)
open import CA29G.Route using (solved)
open import CA30H.Batch

private variable
  A : Set

asked : (m : Nat) → Keys m → Decisions → Nat → Plan A → List Nat → List (Maybe (Won m A))
asked m ws δ f p = routed-all m ws δ f p (solved m ws δ f p)

------------------------------------------------------------------------
-- 1. By hand

-- No number; one; and one past the end alone
fewest : (asked 2 (x , y , tt) [] 2 turns [] ≡ []) × (asked 2 (x , y , tt) [] 2 turns (2 ∷ []) ≡ just (two-keys true false , (y , false) ∷ (x , true) ∷ [] , 1) ∷ [])
       × (asked 2 (x , y , tt) [] 2 turns (4 ∷ []) ≡ nothing ∷ [])
fewest = refl , refl , refl

-- Numbers in no order, one of them twice, and two past the end between them. Rows 1 and 3 go to
-- the second block, and rows 0 and 2 to the first.
in-any-order : asked 2 (x , y , tt) [] 2 turns (3 ∷ 9 ∷ 0 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ [])
  ≡ just (two-keys true true , (y , true) ∷ (x , true) ∷ [] , 2) ∷ nothing ∷ just (two-keys false false , (y , false) ∷ (x , false) ∷ [] , 1)
  ∷ just (two-keys true true , (y , true) ∷ (x , true) ∷ [] , 2) ∷ just (two-keys false true , (y , true) ∷ (x , false) ∷ [] , 2) ∷ nothing
  ∷ just (two-keys true false , (y , false) ∷ (x , true) ∷ [] , 1) ∷ []
in-any-order = refl

-- Two rows with one route, asked for with another row between them
one-route : asked 3 xyz [] 3 uneven (4 ∷ 0 ∷ 3 ∷ [])
  ≡ just (row true true true , (y , true) ∷ (x , true) ∷ [] , 3) ∷ just (row false false true , (y , false) ∷ (z , true) ∷ (x , false) ∷ [] , 1)
  ∷ just (row true true false , (y , true) ∷ (x , true) ∷ [] , 3) ∷ []
one-route = refl

-- Two units of fuel stop the first two of its blocks' paths. The rows that are left have other numbers.
stopped : asked 3 xyz [] 2 uneven (1 ∷ 2 ∷ 0 ∷ []) ≡ just (row true true true , (y , true) ∷ (x , true) ∷ [] , 3) ∷ nothing ∷ just (row true true false , (y , true) ∷ (x , true) ∷ [] , 3) ∷ []
stopped = refl

-- With y decided before, it is on no route.
decided-before : asked 3 xyz ((y , true) ∷ []) 2 uneven (2 ∷ 0 ∷ [])
  ≡ just (row true true true , (x , true) ∷ [] , 3) ∷ just (row false true true , (x , false) ∷ (z , true) ∷ [] , 2) ∷ []
decided-before = refl

-- One unit of fuel: the path of the first row ends in time, and that of the second is cut at x. They part at y.
cut-for-one : replays 2 (x , y , tt) [] 1 equal-values (two-keys false false ∷ two-keys false true ∷ []) ≡ (((y , false) ∷ [] , won 7) , ((y , true) ∷ [] , halted) , tt)
cut-for-one = refl

------------------------------------------------------------------------
-- 2. Wrong on purpose

-- Each row is taken as decided before the search. Then the cut is not seen, and no draw is on a route.
preset : (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) → Batch (Bits m) (End A)
preset m ws δ f p = own (free m ws δ f p)

preset-fails : preset 2 (x , y , tt) [] 1 equal-values (two-keys false false ∷ two-keys false true ∷ []) ≡ (([] , won 7) , ([] , won 7) , tt)
preset-fails = refl

-- If both keys were in fact decided before, for both questions, nothing changes.
preset-neighbour : preset 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 1 equal-values (two-keys false true ∷ two-keys false true ∷ [])
                 ≡ replays 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 1 equal-values (two-keys false true ∷ two-keys false true ∷ [])
preset-neighbour = refl

-- The rows are divided at a key, and the answers aren't put back: first those of one side, then of the other.
heaped : (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) → ID → List (Bits m) → List (End A)
heaped m ws δ f p i ρs = go (map (λ ρ → turn i (assigned m ws δ ρ)) ρs)
  where
  go : List ((ID → Bool) ⊎ (ID → Bool)) → List (End _)
  go qs = listed (lefts qs) (fates f δ (tree p) (lefts qs)) ++ listed (rights qs) (fates f δ (tree p) (rights qs))

in-place : (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) → List (Bits m) → List (End A)
in-place m ws δ f p ρs = listed ρs (replays m ws δ f p ρs)

heaped-fails : heaped 2 (x , y , tt) [] 2 turns y (two-keys false true ∷ two-keys false false ∷ []) ≡ ((y , false) ∷ (x , false) ∷ [] , won 1) ∷ ((y , true) ∷ (x , false) ∷ [] , won 2) ∷ []
heaped-fails = refl

heaped-neighbour : heaped 2 (x , y , tt) [] 2 turns y (two-keys false false ∷ two-keys false true ∷ []) ≡ in-place 2 (x , y , tt) [] 2 turns (two-keys false false ∷ two-keys false true ∷ [])
heaped-neighbour = refl
