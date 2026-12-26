{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24L, closed cases with results written by hand, and two wrong slices refuted.
module CA24L.Controls where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map ; select ; flip)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA20C.Order using (assignments)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; mixed ; again)
open import CA21F.Exact using (literal?)
open import CA21G.Position using (Place)
open import CA21G.Exact using (all-places)
open import CA24L.Slice
open import CA24L.Exact using (drop)

private variable
  A : Set

-- All completions in the order of the paths, with routes and ends
path-table : (m : Nat) → Keys m → Nat → Decisions → Tree A → List (Place m A)
path-table m ws f δ t = all-places m ws δ (ends f δ t)

-- Build everything and sort it by the rows. The first bit counts most.
sorted : {X : Set} (m : Nat) → (X → Bits m) → List X → List X
sorted zero    g ps = ps
sorted (suc m) g ps = sorted m (λ p → snd (g p)) (select (λ p → flip (fst (g p))) ps) ++ sorted m (λ p → snd (g p)) (select (λ p → fst (g p)) ps)

------------------------------------------------------------------------
-- 1. After x the two sides draw y and z in opposite orders. No request has the paths' order.

opposed : Tree Nat
opposed = choice x (choice y (choice z (ret 0) (ret 1)) (choice z (ret 2) (ret 3)))
                   (choice z (choice y (ret 4) (ret 6)) (choice y (ret 5) (ret 7)))

said : Dec A → Bool
said (yes _) = true
said (no _)  = false

never-literal : map (λ ws → said (literal? 3 ws 3 [] opposed))
                    ((x , y , z , tt) ∷ (x , z , y , tt) ∷ (y , x , z , tt) ∷ (y , z , x , tt) ∷ (z , x , y , tt) ∷ (z , y , x , tt) ∷ [])
              ≡ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []
never-literal = refl

-- Each result is the number of its row, so in this order they rise.
kinds : {m : Nat} → List (Place m A) → List (Kind A)
kinds = map λ p → snd (snd p)

in-order : (kinds (slice 3 xyz 3 [] opposed 0 8) ≡ won 0 ∷ won 1 ∷ won 2 ∷ won 3 ∷ won 4 ∷ won 5 ∷ won 6 ∷ won 7 ∷ [])
         × (kinds (path-table 3 xyz 3 [] opposed) ≡ won 0 ∷ won 1 ∷ won 2 ∷ won 3 ∷ won 4 ∷ won 6 ∷ won 5 ∷ won 7 ∷ [])
in-order = refl , refl

-- Three rows from the fifth on. The routes are those of the paths: z before y.
late-page : slice 3 xyz 3 [] opposed 5 3
  ≡ (row true false true , (x , true) ∷ (z , true) ∷ (y , false) ∷ [] , won 5)
  ∷ (row true true false , (x , true) ∷ (z , false) ∷ (y , true) ∷ [] , won 6)
  ∷ (row true true true , (x , true) ∷ (z , true) ∷ (y , true) ∷ [] , won 7) ∷ []
late-page = refl

-- Past the end, across the end, and no rows
edges : (slice 3 xyz 3 [] opposed 8 2 ≡ []) × (kinds (slice 3 xyz 3 [] opposed 7 9) ≡ won 7 ∷ []) × (slice 3 xyz 3 [] opposed 2 0 ≡ [])
edges = refl , refl , refl

-- Building all and sorting gives the same table.
by-sorting : sorted 3 fst (path-table 3 xyz 3 [] opposed) ≡ slice 3 xyz 3 [] opposed 0 8
by-sorting = refl

------------------------------------------------------------------------
-- 2. Repeated keys, decided keys, and little fuel

-- The request names y twice, and the tree draws x twice.
repeated : slice 3 (y , x , y , tt) 1 [] (tree again) 1 2
         ≡ ((false , true , false , tt) , (x , true) ∷ [] , won (true , true)) ∷ ((true , false , true , tt) , (x , false) ∷ [] , won (false , false)) ∷ []
repeated = refl

-- x was decided: four rows, and no x in a route.
preset : slice 3 xyz 2 ((x , true) ∷ []) opposed 1 2
       ≡ (row true false true , (z , true) ∷ (y , false) ∷ [] , won 5) ∷ (row true true false , (z , false) ∷ (y , true) ∷ [] , won 6) ∷ []
preset = refl

-- With two units the third draw is halted. The rows of one halted path are no longer
-- neighbours: the fifth and the seventh row belong to one path.
stopped : slice 3 xyz 2 [] opposed 4 3
        ≡ (row true false false , (x , true) ∷ (z , false) ∷ [] , halted) ∷ (row true false true , (x , true) ∷ (z , true) ∷ [] , halted)
        ∷ (row true true false , (x , true) ∷ (z , false) ∷ [] , halted) ∷ []
stopped = refl

-- A failure, a success and a halted path in one table
three-ends : kinds (slice 3 xyz 2 [] (tree mixed) 3 4) ≡ lost ∷ won 2 ∷ won 2 ∷ halted ∷ []
three-ends = refl

------------------------------------------------------------------------
-- 3. Without coverage the slice is still the table's, but not a permutation of the paths:
-- the request leaves y out. The table reads y as false, and the paths have each row twice.

uncovered : (slice 1 (x , tt) 1 [] (choice y (ret 1) (ret 2)) 0 9 ≡ ((false , tt) , (y , false) ∷ [] , won 1) ∷ ((true , tt) , (y , false) ∷ [] , won 1) ∷ [])
          × (kinds (path-table 1 (x , tt) 1 [] (choice y (ret 1) (ret 2))) ≡ won 1 ∷ won 1 ∷ won 2 ∷ won 2 ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 4. Two wrong slices. The smallest case has two keys, and the tree draws the second one.

xy : Keys 2
xy = x , y , tt

second-first first-only : Tree Nat
second-first = choice y (ret 1) (ret 2)
first-only   = choice x (ret 1) (ret 2)

-- Wrong: the rows of the request, with the ends of the paths at the same positions
by-position : (m : Nat) → Keys m → Nat → Decisions → Tree A → (k n : Nat) → List (Place m A)
by-position m ws f δ t k n = take n (drop k (beside (assignments m ws δ) (path-table m ws f δ t)))
  where
  beside : List (Bits m) → List (Place m _) → List (Place m _)
  beside (ρ ∷ ρs) ((_ , e) ∷ ps) = (ρ , e) ∷ beside ρs ps
  beside _        _              = []

By-position-right : Set
By-position-right = (t : Tree Nat) (k n : Nat) → by-position 2 xy 1 [] t k n ≡ slice 2 xy 1 [] t k n
not-by-position : By-position-right → ⊥
not-by-position h with h second-first 1 1
... | ()

by-position-neighbour : (by-position 2 xy 1 [] first-only 0 4 ≡ slice 2 xy 1 [] first-only 0 4) × (by-position 2 xy 1 [] second-first 0 1 ≡ slice 2 xy 1 [] second-first 0 1)
by-position-neighbour = refl , refl

-- Wrong: a page of the paths, sorted afterwards. Each row has its own end, but the rows are
-- the wrong ones.
sorted-page : (m : Nat) → Keys m → Nat → Decisions → Tree A → (k n : Nat) → List (Place m A)
sorted-page m ws f δ t k n = sorted m fst (take n (drop k (path-table m ws f δ t)))

Sorted-page-right : Set
Sorted-page-right = (t : Tree Nat) (k n : Nat) → sorted-page 2 xy 1 [] t k n ≡ slice 2 xy 1 [] t k n
not-sorted-page : Sorted-page-right → ⊥
not-sorted-page h with h second-first 0 2
... | ()

-- With everything on one page nobody sees it.
sorted-page-neighbour : (sorted-page 2 xy 1 [] second-first 0 4 ≡ slice 2 xy 1 [] second-first 0 4) × (sorted-page 2 xy 1 [] first-only 1 2 ≡ slice 2 xy 1 [] first-only 1 2)
sorted-page-neighbour = refl , refl

------------------------------------------------------------------------
-- 5. A request of 64 keys, computed inside Agda: the last two rows, and past the end

private
  next : ID → ID
  next []          = false ∷ []
  next (false ∷ i) = true ∷ i
  next (true ∷ i)  = false ∷ next i

binary : Nat → ID
binary zero    = []
binary (suc n) = next (binary n)

wide : (n : Nat) → Nat → Keys n
wide zero    k = tt
wide (suc n) k = binary k , wide n (suc k)

crossing : Tree Nat
crossing = choice (binary 0) (choice (binary 1) (choice (binary 63) (ret 0) (ret 1)) fail)
                             (choice (binary 63) (choice (binary 1) (ret 4) (ret 6)) (choice (binary 1) (ret 5) (ret 7)))

wide-ends : (kinds {m = 64} (slice 64 (wide 64 0) 3 [] crossing 18446744073709551614 5) ≡ won 6 ∷ won 7 ∷ [])
          × (kinds {m = 64} (slice 64 (wide 64 0) 3 [] crossing 9223372036854775806 4) ≡ lost ∷ lost ∷ won 4 ∷ won 5 ∷ [])
          × (slice 64 (wide 64 0) 3 [] crossing 18446744073709551616 5 ≡ [])
wide-ends = refl , refl , refl
