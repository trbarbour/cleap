{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, closed cases with results written by hand, and wrong accounts refuted.
module CA27P.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; bit ; var ; _≐_ ; _≠_ ; map)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20C.Controls using (x ; y ; z ; row ; xyz)
open import CA22G.Exact using (_!_ ; mapped)
open import CA26F.Controls using (key-of ; span)
open import CA27P.Apart
open import CA27P.Blocks
open import CA27P.Merge using (Solved ; Weighed)

private variable
  A X : Set

-- What the numbers from 0 on give, `n` of them
from-start : (m : Nat) → List (Solved m (Weighed X)) → Nat → List (Maybe (Bits m × X))
from-start {X = X} m bs n = go n 0
  where
  go : Nat → Nat → List (Maybe (Bits m × X))
  go zero    k = []
  go (suc n) k = chosen m bs k ∷ go n (suc k)

-- For a plan: the rows with their results, and how many there are
plan-blocks : (m : Nat) → Keys m → Decisions → Nat → Plan A → List (Solved m (Weighed (Bits m → A)))
plan-blocks m ws δ f p = solved-blocks m (blocks-of m ws δ f p)

plan-row : (m : Nat) → Keys m → Decisions → Nat → Plan A → Nat → Maybe (Bits m × A)
plan-row m ws δ f p k = mapped (result-of m ws δ) (chosen m (plan-blocks m ws δ f p) k)

plan-rows : (m : Nat) → Keys m → Decisions → Nat → Plan A → Nat → List (Maybe (Bits m × A))
plan-rows m ws δ f p n = map (mapped (result-of m ws δ)) (from-start m (plan-blocks m ws δ f p) n)

always : {n : Nat} → A → Bits n → A
always a _ = a

first : {n : Nat} → Var (suc n)
first = inl tt

second : {n : Nat} → Var (suc (suc n))
second = inr (inl tt)

two-keys : Bool → Bool → Bits 2
two-keys a b = a , b , tt

------------------------------------------------------------------------
-- 1. Blocks that take turns. The plan splits on y, and the request has x first. So the rows
-- change from one block to the other at every step.

turns : Plan Nat
turns = split y (block 1 (x , tt) [] (always 1)) (block 1 (x , tt) [] (always 2))

turns-rows : plan-rows 2 (x , y , tt) [] 2 turns 5
  ≡ just (two-keys false false , 1) ∷ just (two-keys false true , 2) ∷ just (two-keys true false , 1) ∷ just (two-keys true true , 2) ∷ nothing ∷ []
turns-rows = refl

turns-back : map (number-of 2 (plan-blocks 2 (x , y , tt) [] 2 turns)) (two-keys false false ∷ two-keys false true ∷ two-keys true false ∷ two-keys true true ∷ [])
  ≡ just 0 ∷ just 1 ∷ just 2 ∷ just 3 ∷ []
turns-back = refl

-- Three blocks of different sizes, with guards: x ≠ z where y is false, and z where it is true.
uneven : Plan Nat
uneven = split y (block 2 (z , x , tt) (var first ≠ var second ∷ []) (always 1)) (split x (block 1 (z , tt) (var first ≐ bit true ∷ []) (always 2)) (block 0 tt [] (always 3)))

uneven-rows : plan-rows 3 xyz [] 3 uneven 6
  ≡ just (row false false true , 1) ∷ just (row false true true , 2) ∷ just (row true false false , 1) ∷ just (row true true false , 3) ∷ just (row true true true , 3) ∷ nothing ∷ []
uneven-rows = refl

uneven-number : how-many 3 (plan-blocks 3 xyz [] 3 uneven) ≡ 5
uneven-number = refl

-- A row that loses has no number.
uneven-back : map (number-of 3 (plan-blocks 3 xyz [] 3 uneven)) (row true true false ∷ row true false true ∷ []) ≡ just 3 ∷ nothing ∷ []
uneven-back = refl

------------------------------------------------------------------------
-- 2. A collision by projection. Two blocks differ only in y, and the request doesn't name y. If
-- the split's bit is forgotten, both have both rows.

is-shared : {P Q : Set} → P ⊎ Q → Bool
is-shared (inl _) = true
is-shared (inr _) = false

forgetful : List (Block 1 Nat)
forgetful = ([] , 1) ∷ ([] , 2) ∷ []

forgetful-found : is-shared (checked 1 forgetful) ≡ true
forgetful-found = refl

-- Without the check the numbers still have a meaning: a row for each block that has it.
forgetful-rows : from-start 1 (solved-blocks 1 forgetful) 5 ≡ just ((false , tt) , 1) ∷ just ((false , tt) , 2) ∷ just ((true , tt) , 1) ∷ just ((true , tt) , 2) ∷ nothing ∷ []
forgetful-rows = refl

-- The neighbour: with y requested, the bit of the split keeps them apart.
apart-with-y : is-shared (checked 2 ((var second ≐ bit false ∷ [] , 1) ∷ (var second ≐ bit true ∷ [] , 2) ∷ [])) ≡ false
apart-with-y = refl

-- The blocks of a plan are apart for this request, too: a key that isn't named counts as false.
plan-without-y : plan-rows 1 (x , tt) [] 2 turns 3 ≡ just ((false , tt) , 1) ∷ just ((true , tt) , 1) ∷ nothing ∷ []
plan-without-y = refl

-- Two blocks may share a row though no condition is the same: x ≠ y, and x with not y.
hidden-overlap : is-shared (checked 2 ((var first ≠ var second ∷ [] , 1) ∷ (var first ≐ bit true ∷ var second ≐ bit false ∷ [] , 2) ∷ [])) ≡ true
hidden-overlap = refl

------------------------------------------------------------------------
-- 3. Fuel first. After x the plan needs nothing on one side and two draws on the other. With two
-- units the second side is cut. If x is decided first, its draw is free, and the side succeeds.

lopsided : Plan Nat
lopsided = split x (block 0 tt [] (always 1)) (block 2 (y , z , tt) [] (always 2))

lopsided-rows : plan-rows 3 xyz [] 2 lopsided 5
  ≡ just (row false false false , 1) ∷ just (row false false true , 1) ∷ just (row false true false , 1) ∷ just (row false true true , 1) ∷ nothing ∷ []
lopsided-rows = refl

-- Wrong on purpose: the successes with x true, counted with x decided before the search
decided-early : Nat → Nat
decided-early f = how-many 3 (plan-blocks 3 xyz ((x , true) ∷ []) f lopsided)

-- Right: the same condition said of the rows, with the blocks that the search has
said-of-rows : Nat → Nat
said-of-rows f = how-many 3 (solved-blocks 3 (map (λ (gs , g) → (var first ≐ bit true) ∷ gs , g) (blocks-of 3 xyz [] f lopsided)))

not-early : decided-early 2 ≡ said-of-rows 2 → ⊥
not-early ()

early-neighbour : (decided-early 3 ≡ said-of-rows 3) × (said-of-rows 3 ≡ 4)
early-neighbour = refl , refl

------------------------------------------------------------------------
-- 4. Wrong on purpose: the blocks are numbered one after the other. This is right if the plan
-- splits on the first requested key.

one-block : (m : Nat) → Solved m (Weighed X) → List (Solved m (Weighed X))
one-block m b = b ∷ []

in-turn      : (m : Nat) → List (Solved m (Weighed X)) → Nat → Maybe (Bits m × X)
in-turn-from : (m : Nat) → List (Solved m (Weighed X)) → (size k : Nat) → Maybe (Bits m × X) → Maybe (Bits m × X)
in-turn m []       k = nothing
in-turn m (b ∷ bs) k = in-turn-from m bs (how-many m (one-block m b)) k (chosen m (one-block m b) k)
in-turn-from m bs s k (just r) = just r
in-turn-from m bs s k nothing  = in-turn m bs (k - s)
  where open import Agda.Builtin.Nat using (_-_)

turned : Keys 2 → Nat → Maybe (Bits 2 × Nat)
turned ws k = mapped (result-of 2 ws []) (in-turn 2 (plan-blocks 2 ws [] 2 turns) k)

not-in-turn : turned (x , y , tt) 1 ≡ plan-row 2 (x , y , tt) [] 2 turns 1 → ⊥
not-in-turn ()

in-turn-neighbour : turned (y , x , tt) 1 ≡ plan-row 2 (y , x , tt) [] 2 turns 1
in-turn-neighbour = refl

------------------------------------------------------------------------
-- 5. Edges: no block, only blocks that fail, nothing requested, a key requested twice, and
-- decisions made before

edges : (from-start 2 (solved-blocks {X = Nat} 2 []) 1 ≡ nothing ∷ [])
      × (from-start 1 (solved-blocks 1 ((var first ≠ var first ∷ [] , 1) ∷ [])) 1 ≡ nothing ∷ [])
      × (plan-rows 0 tt [] 2 turns 2 ≡ just (tt , 1) ∷ nothing ∷ [])
      × (plan-rows 0 tt [] 0 turns 1 ≡ nothing ∷ [])
edges = refl , refl , refl , refl

twice : plan-rows 3 (y , x , y , tt) [] 2 turns 5
  ≡ just (row false false false , 1) ∷ just (row false true false , 1) ∷ just (row true false true , 2) ∷ just (row true true true , 2) ∷ nothing ∷ []
twice = refl

-- With y decided the split is free, and one unit is enough.
before-it : plan-rows 2 (x , y , tt) ((y , true) ∷ []) 1 turns 3 ≡ just (two-keys false true , 2) ∷ just (two-keys true true , 2) ∷ nothing ∷ []
before-it = refl

------------------------------------------------------------------------
-- 6. A wide request: 65 keys, a split on the last one, and 2^65 rows that take turns

wide : List (Solved 65 (Weighed (Bits 65 → Nat)))
wide = plan-blocks 65 (span 65 0) [] 1 (split (key-of 64) (block 0 tt [] (always 1)) (block 0 tt [] (always 2)))

label-at : Nat → Maybe Nat
label-at k = mapped (λ (ρ , g) → g ρ) (chosen 65 wide k)

wide-rows : (how-many 65 wide ≡ 36893488147419103232)
          × (label-at 18446744073709551616 ≡ just 1) × (label-at 18446744073709551617 ≡ just 2) × (label-at 36893488147419103232 ≡ nothing)
wide-rows = refl , refl , refl , refl
