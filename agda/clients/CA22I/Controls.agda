{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22I, closed cases with results written by hand, and wrong accounts refuted.
module CA22I.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; ret ; choice ; Tree ; Exhausted ; cut ; search ; status ; _≤_)
open import CA14C.Program using (Keys ; Guards ; bit ; var ; _≐_ ; _≠_ ; map ; satisfies)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Controls using (x ; y ; z ; xyz ; mixed)
open import CA22I.Bounds
open import CA22I.Exact

private variable
  A : Set

-- For the request x, y, z: the basic interval and the checked one at a fuel, and the final number
both-at : Nat → Decisions → Plan A → (Nat × Nat) × (Nat × Nat)
both-at f δ p = interval 3 xyz f δ (tree p) , checked-interval 3 xyz f δ p

last : Decisions → Plan A → Nat
last δ p = final 3 xyz δ (tree p)

------------------------------------------------------------------------
-- 1. Blocks that fuel stops before their first draw

first second : {n : Nat} → _
first  {n} = var {suc (suc n)} (inl tt)
second {n} = var {suc (suc n)} (inr (inl tt))

-- x is true and x is false: no row can win, and one check says so.
impossible : Plan Nat
impossible = block 2 (x , y , tt) (first ≐ bit true ∷ first ≐ bit false ∷ []) λ _ → 1

impossible-now : (both-at 0 [] impossible ≡ ((0 , 8) , (0 , 0))) × (last [] impossible ≡ 0)
impossible-now = refl , refl

-- The status stays the search's own: it says that fuel stopped a path, not that a row can win.
still-cut : (status (search 0 [] (tree impossible)) ≡ cut) × (status (search 1 [] (tree impossible)) ≡ cut)
still-cut = refl , refl

-- A guard that always holds: every row wins in the end, and the check changes nothing.
tautology : Plan Nat
tautology = block 2 (x , y , tt) (first ≐ first ∷ []) λ _ → 1

tautology-now : (both-at 0 [] tautology ≡ ((0 , 8) , (0 , 8))) × (both-at 1 [] tautology ≡ ((0 , 8) , (0 , 8))) × (last [] tautology ≡ 8)
tautology-now = refl , refl , refl

-- One key at two positions can't have two bits. Two keys can.
apart : Keys 2 → Plan Nat
apart ks = block 2 ks (first ≠ second ∷ []) λ _ → 1

repeated : (both-at 0 [] (apart (x , x , tt)) ≡ ((0 , 8) , (0 , 0))) × (both-at 0 [] (apart (x , y , tt)) ≡ ((0 , 8) , (0 , 8)))
         × (last [] (apart (x , x , tt)) ≡ 0) × (last [] (apart (x , y , tt)) ≡ 4)
repeated = refl , refl , refl , refl

-- What was decided before counts too.
preset : both-at 0 ((x , false) ∷ []) (block 2 (x , y , tt) (first ≐ bit true ∷ []) λ _ → 1) ≡ ((0 , 4) , (0 , 0))
preset = refl

------------------------------------------------------------------------
-- 2. Mixed fates, fuel by fuel. At 2 two rows have won, two wait, and one of these wins.

mixed-bounds : map (λ f → both-at f [] mixed) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ ((0 , 8) , (0 , 8)) ∷ ((0 , 4) , (0 , 4)) ∷ ((2 , 4) , (2 , 4)) ∷ ((3 , 3) , (3 , 3)) ∷ []
mixed-bounds = refl

mixed-last : last [] mixed ≡ 3
mixed-last = refl

-- A stopped split isn't looked into. One unit later both blocks are reached.
hidden : Plan Nat
hidden = split z impossible impossible

hidden-bounds : (both-at 0 [] hidden ≡ ((0 , 8) , (0 , 8))) × (both-at 1 [] hidden ≡ ((0 , 8) , (0 , 0)))
hidden-bounds = refl , refl

------------------------------------------------------------------------
-- 3. Wrong accounts

-- A stopped row counts as lost.
Stopped-lost : Set
Stopped-lost = (p : Plan Nat) (f : Nat) → last [] p ≤ fst (interval 3 xyz f [] (tree p))
not-stopped-lost : Stopped-lost → ⊥
not-stopped-lost h = h mixed 2

-- If no waiting row can win, the search is said to be complete.
Settles-status : Set
Settles-status = (p : Plan Nat) (f : Nat) → fst (checked-interval 3 xyz f [] p) ≡ snd (checked-interval 3 xyz f [] p) → Exhausted (status (search f [] (tree p)))
not-settles-status : Settles-status → ⊥
not-settles-status h = h impossible 0 refl

-- A block is given up as soon as one of its rows fails.
every : (A → Bool) → List A → Bool
every p []       = true
every p (ρ ∷ ρs) = p ρ && every p ρs

strict : (n : Nat) → Keys n → Guards n → Decisions → Bool
strict n ks gs δ = every (satisfies n gs) (solved n δ ks [])

Strict-right : Set
Strict-right = (gs : Guards 2) → strict 2 (x , y , tt) gs [] ≡ false → last [] (block 2 (x , y , tt) gs λ _ → 1) ≡ 0
not-strict : Strict-right → ⊥
not-strict h with h (first ≐ bit true ∷ []) refl
... | ()

-- The request must cover the tree. This one leaves y out, and each row wins on both sides:
-- the numbers count it twice, and more fuel raises even the upper one.
beside : Tree Nat
beside = choice y (ret 1) (ret 2)

uncovered : (interval 1 (x , tt) 0 [] beside ≡ (0 , 2)) × (interval 1 (x , tt) 1 [] beside ≡ (4 , 4)) × (final 1 (x , tt) [] beside ≡ 2)
uncovered = refl , refl , refl
