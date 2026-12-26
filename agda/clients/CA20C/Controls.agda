{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20C, closed cases with results written by hand, and wrong accounts refuted.
module CA20C.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_ ; to ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA19B.Plan
open import CA19B.Table using (completions)
open import CA20C.Ends
open import CA20C.Assign
open import CA20C.Partition
open import CA20C.Match
open import CA20C.Order

private variable
  A B : Set

x y z : ID
x = false ∷ []
y = true ∷ []
z = false ∷ false ∷ []

refuse : Guards 0
refuse = bit true ≐ bit false ∷ []

-- The last draw must be true.
wants : Guards 1
wants = var (inl tt) ≐ bit true ∷ []

row : Bool → Bool → Bool → Bits 3
row a b c = a , b , c , tt

xyz : Keys 3
xyz = x , y , z , tt

------------------------------------------------------------------------
-- 1. The review's three bits: `x`, then `y` after false and `z` after true

three : Plan Nat
three = split x (block 1 (y , tt) [] λ ρ → side (fst ρ) 0 1) (block 1 (z , tt) [] λ ρ → side (fst ρ) 2 3)

three-asks : Asks-only 3 xyz [] three
three-asks = inl (inl tt , refl) , (λ { (inl _) → inl (inr (inl tt) , refl) }) , λ { (inl _) → inl (inr (inr (inl tt)) , refl) }

lexicographic path-order : List (Bits 3)
lexicographic = row false false false ∷ row false false true ∷ row false true false ∷ row false true true
              ∷ row true false false ∷ row true false true ∷ row true true false ∷ row true true true ∷ []
path-order    = row false false false ∷ row false false true ∷ row false true false ∷ row false true true
              ∷ row true false false ∷ row true true false ∷ row true false true ∷ row true true true ∷ []

three-tables : (assignments 3 xyz [] ≡ lexicographic) × (by-path 3 xyz [] (ends 2 [] (tree three)) ≡ path-order)
three-tables = refl , refl

not-literal : path-order ≡ lexicographic → ⊥
not-literal ()

-- The permutation, by the theorem
three-permutation : (ρ : Bits 3) → ρ ∈ path-order ≅ ρ ∈ lexicographic
three-permutation = permutation 3 xyz [] (tree three) (covers 3 xyz [] three three-asks) 2

-- A position moves: `110` is number 5 on the one side and number 6 on the other.
at : {v : A} (xs : List A) → v ∈ xs → Nat
at (w ∷ ws) (inl _) = 0
at (w ∷ ws) (inr m) = suc (at ws m)

moved : at lexicographic (to (three-permutation (row true true false)) (inr (inr (inr (inr (inr (inl refl))))))) ≡ 6
moved = refl

-- All six orders of the three keys. Each table is written as rows of `x`, `y`, `z`.
priority : Keys 3 → (Bits 3 → Bits 3) → List (Bits 3)
priority ws g = map g (assignments 3 ws [])

Not : List (Bits 3) → Set
Not xs = path-order ≡ xs → ⊥

no-priority : Not (priority (x , y , z , tt) λ { (a , b , c , _) → row a b c })
            × Not (priority (x , z , y , tt) λ { (a , c , b , _) → row a b c })
            × Not (priority (y , x , z , tt) λ { (b , a , c , _) → row a b c })
            × Not (priority (y , z , x , tt) λ { (b , c , a , _) → row a b c })
            × Not (priority (z , x , y , tt) λ { (c , a , b , _) → row a b c })
            × Not (priority (z , y , x , tt) λ { (c , b , a , _) → row a b c })
no-priority = (λ ()) , (λ ()) , (λ ()) , (λ ()) , (λ ()) , λ ()

-- So the sufficient condition fails for it: `z` is drawn while `y` is still open.
three-unordered : Ordered 3 xyz [] (tree three) → ⊥
three-unordered (_ , _ , () , _)

------------------------------------------------------------------------
-- 2. The order of the paths is another matter than the order of the assignments.

path-numbers : answers (search 2 [] (tree three)) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
path-numbers = refl

given : (m : Nat) → Keys m → Decisions → Plan A → List (Bits m) → List (Maybe A)
given m ws δ p = map λ ρ → result-under (assigned m ws δ ρ) p

-- Each path's number, for each assignment in both orders
numbers-by-path numbers-in-order : List (Maybe Nat)
numbers-by-path  = just 0 ∷ just 0 ∷ just 1 ∷ just 1 ∷ just 2 ∷ just 2 ∷ just 3 ∷ just 3 ∷ []
numbers-in-order = just 0 ∷ just 0 ∷ just 1 ∷ just 1 ∷ just 2 ∷ just 3 ∷ just 2 ∷ just 3 ∷ []

numbers : (given 3 xyz [] three path-order ≡ numbers-by-path) × (given 3 xyz [] three lexicographic ≡ numbers-in-order)
numbers = refl , refl

-- Each number once, where it is first: the paths have the search's order in both.
same-nat : Nat → Nat → Bool
same-nat zero    zero    = true
same-nat zero    (suc _) = false
same-nat (suc _) zero    = false
same-nat (suc m) (suc n) = same-nat m n

firsts : List (Maybe Nat) → List Nat
firsts []             = []
firsts (nothing ∷ ns) = firsts ns
firsts (just n ∷ ns)  = n ∷ select (λ k → flip (same-nat n k)) (firsts ns)

projections-agree : (firsts numbers-by-path ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []) × (firsts numbers-in-order ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
projections-agree = refl , refl

------------------------------------------------------------------------
-- 3. A constant result. Four paths, eight assignments, one value.

sevens : Plan Nat
sevens = split x (block 1 (y , tt) [] λ _ → 7) (block 1 (z , tt) [] λ _ → 7)

four-sevens : answers (search 2 [] (tree sevens)) ≡ 7 ∷ 7 ∷ 7 ∷ 7 ∷ []
four-sevens = refl

-- The results cannot show that the two tables differ.
order-unseen : given 3 xyz [] sevens path-order ≡ given 3 xyz [] sevens lexicographic
order-unseen = refl

-- The occurrences can: each has its own route.
routes : {v : Nat} → v ∈ answers (search 2 [] (tree sevens)) → Route
routes = path-of 2 [] (tree sevens)

own-routes : (routes (inl refl) ≡ (x , false) ∷ (y , false) ∷ [])
           × (routes (inr (inl refl)) ≡ (x , false) ∷ (y , true) ∷ [])
           × (routes (inr (inr (inl refl))) ≡ (x , true) ∷ (z , false) ∷ [])
           × (routes (inr (inr (inr (inl refl)))) ≡ (x , true) ∷ (z , true) ∷ [])
own-routes = refl , refl , refl , refl

sevens-asks : Asks-only 3 xyz [] sevens
sevens-asks = inl (inl tt , refl) , (λ { (inl _) → inl (inr (inl tt) , refl) }) , λ { (inl _) → inl (inr (inr (inl tt)) , refl) }

-- The assignment `110` belongs to the third of the four equal answers.
third : at _ (fst (to (satisfying≅occurrences 3 xyz [] sevens sevens-asks 2 tt 7 (row true true false)) (((tt , tt , tt , tt) , ((tt , tt , tt) , (tt , tt) , tt , tt)) , refl))) ≡ 2
third = refl

------------------------------------------------------------------------
-- 4. Three classes in one search: failed, successful, stopped

mixed : Plan Nat
mixed = split x (block 0 tt refuse λ _ → 1) (split y (block 0 tt [] λ _ → 2) (block 1 (z , tt) wants λ _ → 3))

labels : Nat → List (Bits 3 × Kind Nat)
labels f = each′ (ends f [] (tree mixed))
  where
  each′ : List (End Nat) → List (Bits 3 × Kind Nat)
  each′ []       = []
  each′ (e ∷ es) = map (_, snd e) (completions 3 xyz [] (fst e)) ++ each′ es

mixed-at-two : labels 2 ≡ (row false false false , lost) ∷ (row false false true , lost) ∷ (row false true false , lost) ∷ (row false true true , lost)
                        ∷ (row true false false , won 2) ∷ (row true false true , won 2)
                        ∷ (row true true false , halted) ∷ (row true true true , halted) ∷ []
mixed-at-two = refl

-- With one unit more the two stopped rows differ: one fails, the other succeeds.
mixed-at-three : labels 3 ≡ (row false false false , lost) ∷ (row false false true , lost) ∷ (row false true false , lost) ∷ (row false true true , lost)
                          ∷ (row true false false , won 2) ∷ (row true false true , won 2)
                          ∷ (row true true false , lost) ∷ (row true true true , won 3) ∷ []
mixed-at-three = refl

mixed-search : (search 2 [] (tree mixed) ≡ outcome (2 ∷ []) cut) × (search 3 [] (tree mixed) ≡ outcome (2 ∷ 3 ∷ []) exhausted)
mixed-search = refl , refl

-- Each assignment knows its own price without the search.
prices : map (λ ρ → price (assigned 3 xyz [] ρ) [] (tree mixed)) lexicographic ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 3 ∷ 3 ∷ []
prices = refl

------------------------------------------------------------------------
-- 5. Presets, repeated keys, unused variables

-- `x` was decided, so half of the table is gone and `z` costs the only unit.
preset : (search 1 ((x , true) ∷ []) (tree three) ≡ outcome (2 ∷ 3 ∷ []) exhausted)
       × (assignments 3 xyz ((x , true) ∷ []) ≡ row true false false ∷ row true false true ∷ row true true false ∷ row true true true ∷ [])
       × (by-path 3 xyz ((x , true) ∷ []) (ends 1 ((x , true) ∷ []) (tree three)) ≡ row true false false ∷ row true true false ∷ row true false true ∷ row true true true ∷ [])
preset = refl , refl , refl

-- The plan draws `x` twice, and the caller names `x` twice: two assignments, not four.
again : Plan (Bool × Bool)
again = block 2 (x , x , tt) [] λ ρ → fst ρ , fst (snd ρ)

repeated : (answers (search 1 [] (tree again)) ≡ (false , false) ∷ (true , true) ∷ [])
         × (assignments 2 (x , x , tt) [] ≡ (false , false , tt) ∷ (true , true , tt) ∷ [])
         × (by-path 2 (x , x , tt) [] (ends 1 [] (tree again)) ≡ (false , false , tt) ∷ (true , true , tt) ∷ [])
repeated = refl , refl , refl

-- `z` is never drawn. Every path has it twice, and the paths stay two.
unused : (answers (search 1 [] (tree again)) ≡ (false , false) ∷ (true , true) ∷ [])
       × (by-path 2 (x , z , tt) [] (ends 1 [] (tree again)) ≡ (false , false , tt) ∷ (false , true , tt) ∷ (true , false , tt) ∷ (true , true , tt) ∷ [])
unused = refl , refl

------------------------------------------------------------------------
-- 6. Wrong accounts, each wrong in one respect

-- The word leaves out a key that is drawn: one assignment then completes two paths.
Uncovered : Set₁
Uncovered = (A : Set) (m : Nat) (ws : Keys m) (p : Plan A) (f : Nat) (ρ : Bits m) (s t : Completed m ws [] (ends f [] (tree p)) ρ) → s ≡ t
not-uncovered : Uncovered → ⊥
not-uncovered u = apart (cong (λ s → fst (fst s)) (u _ 1 (x , tt) three 2 (false , tt)
  (_ , inl refl , (refl , tt) , (tt , tt)) (_ , inr (inl refl) , (refl , tt) , (tt , tt))))
  where
  apart : _≡_ {A = Route} ((x , false) ∷ (y , false) ∷ []) ((x , false) ∷ (y , true) ∷ []) → ⊥
  apart ()

-- A stopped assignment is counted as a failed one.
StoppedFails : Set
StoppedFails = (p : Plan Nat) (asks : Asks-only 3 xyz [] p) (f : Nat) (ρ : Bits 3) → Stopped 3 xyz [] p asks f ρ → result-under (assigned 3 xyz [] ρ) p ≡ nothing
not-stopped-fails : StoppedFails → ⊥
not-stopped-fails s with s three three-asks 0 (row false false false) (([] , halted) , (inl refl , ((tt , tt , tt , tt) , (tt , tt , tt) , (tt , tt) , tt , tt)) , tt)
... | ()

-- It isn't enough that each path draws its keys in the word's order: this one draws `x` and
-- then `z`, and leaves `y` open between them.
skipping : Plan Nat
skipping = block 2 (x , z , tt) [] λ _ → 7

skips : by-path 3 xyz [] (ends 2 [] (tree skipping)) ≡ assignments 3 xyz [] → ⊥
skips ()

-- With the unused key last the condition holds, and the two lists are the same.
skipping-ordered : Ordered 3 (x , z , y , tt) [] (tree skipping)
skipping-ordered = refl , (refl , tt , tt) , (refl , tt , tt)

skipping-literal : by-path 3 (x , z , y , tt) [] (ends 2 [] (tree skipping)) ≡ assignments 3 (x , z , y , tt) []
skipping-literal = literal 3 (x , z , y , tt) 2 [] (tree skipping) skipping-ordered
