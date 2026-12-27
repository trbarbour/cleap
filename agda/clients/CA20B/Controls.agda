{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20B, closed cases with results written by hand, and wrong ways to share a route.
module CA20B.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19A.Compile using (added)
open import CA19B.Told using (told)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20B.Shared
open import CA20B.Work
open import CA20B.Plans

a b : ID
a = false ∷ []
b = true ∷ []

one-pass : Nat → Decisions → Plan Nat → Outcome Nat
one-pass = shared rows-B

-- Looks at splits, prices, calls of the solver
Counts : Set
Counts = Nat × (Nat × Nat)

counts : Noted Nat → Counts
counts (noted _ x y z) = x , y , z

one-walk branch-by-branch : Nat → Decisions → Plan Nat → Counts
one-walk         f δ p = counts (walked rows-B f δ p)
branch-by-branch f δ p = counts (each-branch f δ (branches p))

------------------------------------------------------------------------
-- 1. No fuel, and two open branches: one place where the search stops, and two branches

two-open : Plan Nat
two-open = split a (always 1) (always 2)

no-fuel : (one-pass 0 [] two-open ≡ outcome [] cut) × (size (stopped 0 [] two-open) ≡ 2)
no-fuel = refl , refl
no-fuel-counts : (one-walk 0 [] two-open ≡ (1 , 0 , 0)) × (branch-by-branch 0 [] two-open ≡ (2 , 2 , 0))
no-fuel-counts = refl , refl
one-unit : (one-pass 1 [] two-open ≡ outcome (1 ∷ 2 ∷ []) exhausted) × (one-walk 1 [] two-open ≡ (1 , 2 , 2))
one-unit = refl , refl

------------------------------------------------------------------------
-- 2. The early answer. The other side needs two units.

early : Plan Nat
early = split a (always 7) (one-bit b)

early-found : (one-pass 1 [] early ≡ outcome (7 ∷ []) cut) × (one-pass 2 [] early ≡ outcome (7 ∷ 0 ∷ 1 ∷ []) exhausted)
early-found = refl , refl

-- Wrong: the greatest price on any way is asked for at the start.
deepest : Plan Nat → Nat
deepest (block n _ _ _) = n
deepest (split _ p q)   = suc (max (deepest p) (deepest q))

depth-first-paid : Nat → Decisions → Plan Nat → Outcome Nat
depth-first-paid f δ p = by (enough (deepest p) f)
  where
  by : Bool → Outcome Nat
  by true  = one-pass f δ p
  by false = outcome [] cut

DepthIsEnough : Set
DepthIsEnough = (f : Nat) (δ : Decisions) (p : Plan Nat) → depth-first-paid f δ p ≡ from-store f δ p
early-lost : DepthIsEnough → ⊥
early-lost d with cong (λ o → size (answers o)) (d 1 [] early)
... | ()

------------------------------------------------------------------------
-- 3. What isn't reached isn't looked at. The other side has 2^200 blocks, and these are checked at once.

skipped : (one-pass 0 ((([]) , false) ∷ []) (lopsided 200) ≡ outcome (7 ∷ []) exhausted) × (one-walk 0 (([] , false) ∷ []) (lopsided 200) ≡ (1 , 1 , 1))
skipped = refl , refl
unpaid-split : (one-pass 0 [] (full 200 []) ≡ outcome [] cut) × (one-walk 0 [] (full 200 []) ≡ (1 , 0 , 0))
unpaid-split = refl , refl
-- One unit pays for the first split, and then both sides stop at once.
one-paid : one-walk 1 [] (full 200 []) ≡ (3 , 0 , 0)
one-paid = refl

------------------------------------------------------------------------
-- 4. How often. A full tree, a long stem, and a stem whose first bit was decided against the rest

full-3 : (one-walk 4 [] (full 3 []) ≡ (7 , 8 , 8)) × (branch-by-branch 4 [] (full 3 []) ≡ (24 , 8 , 8))
full-3 = refl , refl
stem-4 : (one-walk 5 [] (stem 4 []) ≡ (4 , 5 , 5)) × (branch-by-branch 5 [] (stem 4 []) ≡ (14 , 5 , 5))
stem-4 = refl , refl
against-4 : (one-walk 5 (([] , false) ∷ []) (stem 4 []) ≡ (1 , 1 , 1)) × (branch-by-branch 5 (([] , false) ∷ []) (stem 4 []) ≡ (5 , 1 , 1))
against-4 = refl , refl
-- Fuel for two splits of four: the third is looked at. All five branches get a price.
short-stem : (one-walk 2 [] (stem 4 []) ≡ (3 , 2 , 2)) × (branch-by-branch 2 [] (stem 4 []) ≡ (14 , 5 , 2)) × (one-pass 2 [] (stem 4 []) ≡ outcome (2 ∷ 2 ∷ []) cut)
short-stem = refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong walks

again : Plan Nat
again = split a (one-bit a) (one-bit a)

again-found : (one-pass 1 [] again ≡ outcome (0 ∷ 1 ∷ []) exhausted) × (from-store 1 [] again ≡ outcome (0 ∷ 1 ∷ []) exhausted)
again-found = refl , refl

-- The decision of the split isn't carried to the block.
forgetful : Nat → Decisions → Plan Nat → Outcome Nat
forgetful f δ (block n ks gs g) = one-pass f δ (block n ks gs g)
forgetful f δ (split i p q)     = by (decided i δ) f
  where
  by : Maybe Bool → Nat → Outcome Nat
  by (just false) f       = forgetful f δ p
  by (just true)  f       = forgetful f δ q
  by nothing      zero    = outcome [] cut
  by nothing      (suc f) = join (forgetful f δ p) (forgetful f δ q)
Forgetting : Set
Forgetting = (f : Nat) (δ : Decisions) (p : Plan Nat) → forgetful f δ p ≡ from-store f δ p
not-forgetting : Forgetting → ⊥
not-forgetting h with cong (λ o → size (answers o)) (h 2 [] again)
... | ()

-- The unit for the split isn't taken off.
unpaid-walk : Nat → Decisions → Plan Nat → Outcome Nat
unpaid-walk f δ (block n ks gs g) = one-pass f δ (block n ks gs g)
unpaid-walk f δ (split i p q)     = by (decided i δ) f
  where
  by : Maybe Bool → Nat → Outcome Nat
  by (just false) f       = unpaid-walk f δ p
  by (just true)  f       = unpaid-walk f δ q
  by nothing      zero    = outcome [] cut
  by nothing      (suc _) = join (unpaid-walk f ((i , false) ∷ δ) p) (unpaid-walk f ((i , true) ∷ δ) q)
SplitsAreFree : Set
SplitsAreFree = (f : Nat) (δ : Decisions) (p : Plan Nat) → unpaid-walk f δ p ≡ from-store f δ p
not-free : SplitsAreFree → ⊥
not-free h with cong status (h 1 [] early)
... | ()

------------------------------------------------------------------------
-- 6. The translations of keys: other conditions, and the same rows

thrice : Keys 3
thrice = a , a , a , tt

-- CA19B said until 27 December 2026 of each pair of places that they are equal. Now it has CA19A's.
by-pairs : Guards 3
by-pairs = var (inl tt) ≐ var (inr (inl tt)) ∷ var (inl tt) ≐ var (inr (inr (inl tt))) ∷ var (inr (inl tt)) ≐ var (inr (inr (inl tt))) ∷ []

conditions : (size (added 3 [] thrice) ≡ 2) × (size (told 3 [] thrice) ≡ 2) × (size by-pairs ≡ 3)
conditions = refl , refl , refl
rows-alike : (rows-A 3 [] thrice [] ≡ (false , false , false , tt) ∷ (true , true , true , tt) ∷ []) × (rows-B 3 [] thrice [] ≡ (false , false , false , tt) ∷ (true , true , true , tt) ∷ [])
           × (by-store 3 by-pairs ≡ rows-A 3 [] thrice [])
rows-alike = refl , refl , refl
