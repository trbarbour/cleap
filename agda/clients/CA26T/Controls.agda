{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T, closed cases with numbers written by hand, and where uniformity fails.
module CA26T.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (Decisions)
open import CA14C.Program
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA19B.Plan using (block)
open import CA19B.Told using (solved)
open import CA20C.Controls using (x ; y ; z ; xyz)
open import CA25D.Direct using (solutions ; winners)
open import CA25E.Prefixes using (walk ; feasible-prefixes ; lower)
open import CA26T.Exact using (nth)
open import CA26T.Paid using (fitting-with)
open import CA26T.Prefixes

a b c : Term 3
a = var (inl tt)
b = var (inr (inl tt))
c = var (inr (inr (inl tt)))

row : Bool → Bool → Bool → Bits 3
row p q r = p , q , r , tt

------------------------------------------------------------------------
-- 1. Possible prefixes, open names after one, and solutions of the block

numbers : (f : Nat) → Decisions → Keys 3 → Guards 3 → Nat × (Nat × Nat)
numbers f δ ks gs = size (possible 3 ks gs f δ) , open-after 3 ks gs f δ , solutions 3 δ ks gs

-- a = b. After x two rows for either bit; after x and y two of the four prefixes are impossible.
equal : (numbers 0 [] xyz (a ≐ b ∷ []) ≡ (1 , 2 , 4)) × (numbers 1 [] xyz (a ≐ b ∷ []) ≡ (2 , 1 , 4))
      × (numbers 2 [] xyz (a ≐ b ∷ []) ≡ (2 , 1 , 4)) × (numbers 3 [] xyz (a ≐ b ∷ []) ≡ (4 , 0 , 4))
equal = refl , refl , refl , refl

-- With a sign, a bit, a repeated key, an earlier decision, and conditions that contradict each other
more : (numbers 1 [] xyz (a ≠ c ∷ []) ≡ (2 , 1 , 4)) × (numbers 1 [] xyz (a ≐ bit true ∷ []) ≡ (1 , 2 , 4))
     × (numbers 1 [] (x , y , x , tt) [] ≡ (2 , 1 , 4)) × (numbers 1 ((x , true) ∷ []) xyz (a ≐ b ∷ []) ≡ (1 , 1 , 2))
     × (numbers 1 [] xyz (a ≐ b ∷ a ≠ b ∷ []) ≡ (0 , 0 , 0))
more = refl , refl , refl , refl , refl

-- At a block that one unit stops, CA25E counts these prefixes. The request has a key more.
three : Keys 3
three = x , y , z , tt
two-of-them : Keys 2
two-of-them = x , y , tt

beside : (need 2 [] two-of-them ≡ 2) × (feasible-prefixes 3 three (walk 3 three 1 [] (block 2 two-of-them [] λ ρ → ρ)) ≡ 2)
       × (lower 3 three [] (walk 3 three 1 [] (block 2 two-of-them [] λ ρ → ρ)) ≡ 4) × (winners 3 three 2 [] two-of-them [] ≡ 8)
beside = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Selection. A solution stands for w assignments; the second number is the place among them.

apart : Guards 3
apart = a ≠ c ∷ []

in-order : (solved 3 [] xyz apart ≡ row false false true ∷ row false true true ∷ row true false false ∷ row true true false ∷ [])
         × (selected 3 xyz apart 1 1 [] 0 ≡ just (row false false true , 0)) × (selected 3 xyz apart 1 1 [] 1 ≡ just (row false true true , 0))
         × (selected 3 xyz apart 1 1 [] 2 ≡ just (row true false false , 0)) × (selected 3 xyz apart 1 1 [] 3 ≡ just (row true true false , 0))
         × (selected 3 xyz apart 1 1 [] 4 ≡ nothing)
in-order = refl , refl , refl , refl , refl , refl

-- Three assignments for each solution. Ten is the second one of the fourth solution.
weighted : (selected 3 xyz apart 3 1 [] 10 ≡ just (row true true false , 1)) × (selected 3 xyz apart 3 2 [] 10 ≡ just (row true true false , 1))
         × (selected 3 xyz apart 3 1 [] 12 ≡ nothing) × (selected 3 xyz apart 0 1 [] 0 ≡ nothing)
weighted = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. An impossible prefix must not be skipped as if it had rows.

under : Guards 3 → Decisions → List (Bits 3)
under gs ε = solved 3 ε xyz gs

both-equal : Guards 3
both-equal = a ≐ b ∷ []

impossible-kept : (in-it (prefix-of 2 (paid 3 2 [] xyz) 2) (λ ε → nth (under both-equal ε)) ≡ nothing)
                × (in-it (prefix-of 2 (possible 3 xyz both-equal 2 []) 2) (λ ε → nth (under both-equal ε)) ≡ just (row true true false))
                × (nth (solved 3 [] xyz both-equal) 2 ≡ just (row true true false))
impossible-kept = refl , refl , refl

------------------------------------------------------------------------
-- 4. Where prefixes are not alike

-- Prefixes that decide different keys
other-keys : (size (under [] ((x , true) ∷ [])) ≡ 4) × (size (under [] ((x , true) ∷ (y , true) ∷ [])) ≡ 2)
other-keys = refl , refl

-- "a or b" is no conjunction of these guards. With x paid: 2 rows of three bits after false, 4 after true.
either : Bits 3 → Bool
either (p , q , _) = p || q

Alike : Set
Alike = (ε η : Decisions) → ε ∈ paid 3 1 [] xyz → η ∈ paid 3 1 [] xyz → size (fitting-with 3 ε xyz either) ≡ size (fitting-with 3 η xyz either)

disjunction : (paid 3 1 [] xyz ≡ ((x , false) ∷ []) ∷ ((x , true) ∷ []) ∷ [])
            × (size (fitting-with 3 ((x , false) ∷ []) xyz either) ≡ 2) × (size (fitting-with 3 ((x , true) ∷ []) xyz either) ≡ 4)
disjunction = refl , refl , refl

not-alike : Alike → ⊥
not-alike h with h ((x , false) ∷ []) ((x , true) ∷ []) (inl refl) (inr (inl refl))
... | ()

-- Skipping then loses rows, with either number. The list itself is still that of the block.
by-either : Decisions → List (Bits 3)
by-either ε = fitting-with 3 ε xyz either

rows-lost : (nth (each (paid 3 1 [] xyz) by-either) 5 ≡ just (row true true true)) × (nth (by-either []) 5 ≡ just (row true true true))
          × (in-it (prefix-of 2 (paid 3 1 [] xyz) 5) (λ ε → nth (by-either ε)) ≡ nothing) × (in-it (prefix-of 4 (paid 3 1 [] xyz) 2) (λ ε → nth (by-either ε)) ≡ nothing)
rows-lost = refl , refl , refl , refl

-- A weight that depends on the solution: three assignments if a, else one. The prefixes have
-- equally many solutions, and not equally many assignments.
uneven : Bits 3 → List Nat
uneven (true  , _) = 0 ∷ 1 ∷ 2 ∷ []
uneven (false , _) = 0 ∷ []

uneven-weights : (size (each (under [] ((x , false) ∷ [])) uneven) ≡ 4) × (size (each (under [] ((x , true) ∷ [])) uneven) ≡ 12)
uneven-weights = refl , refl
