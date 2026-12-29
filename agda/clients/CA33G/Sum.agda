{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33G, the part that runs: the mass of a block, if a visible tuple weighs a finite sum of CA32G's products. Each
-- term is a table with two weights for each visible position. The conditions of the block are solved once for
-- all terms, and its names are gone through once. A tuple counts once in each term, however many rows show it.
module CA33G.Sum where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Language using (Val ; Var)
open import CA13H.Store using (Store ; not ; solve)
open import CA15D.Rows using (Row)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Image using (nought)
open import CA27F.Union using (Block ; names ; selected ; says ; joint)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA29F.Weights using (Pair ; both ; Table)
open import CA30D.Triples using (prefixes ; module Corrected)
open import CA32G.Product using (weigh ; seen-pair ; others ; fixed-bits) renaming (lower-limit to lower-of ; upper-limit to upper-of)

private variable
  j n : Nat
  A B : Set

map : (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

added : List Nat → Nat
added []       = 0
added (k ∷ ks) = k + added ks

-- THE WEIGHT of a tuple. Terms may overlap, and then their weights are added.
Terms : Nat → Set
Terms j = List (Table j)

weighs : (j : Nat) → Terms j → Val j → Nat
weighs j Ps v = added (map (λ P → weigh j P v) Ps)

------------------------------------------------------------------------
-- 1. All terms in one walk along the names. For each of them it is CA32G's `product`.

in-each : List Nat → List Nat → List Nat
in-each (a ∷ as) (b ∷ bs) = a * b ∷ in-each as bs
in-each _        _        = []

products  : (w j : Nat) → Store w → Row w j → Terms j → List Nat
products′ : Bool → (w j : Nat) → Store w → Row (suc w) j → Terms j → List Nat
products zero    j σ             r Ps = map (fixed-bits j r) Ps
products (suc w) j (σ , just h)  r Ps = products w j σ (older w j h r) Ps
products (suc w) j (σ , nothing) r Ps = products′ (mentions w j r) w j σ r Ps
products′ true  w j σ r Ps = in-each (products w j σ (older w j nought r) (map (others w j r) Ps)) (map (λ P → both (seen-pair w j r P)) Ps)
products′ false w j σ r Ps = products w j σ (older w j nought r) Ps

in-store : (b : Block j) → Terms j → Maybe (Store (names b)) → Nat
in-store     b Ps nothing  = 0
in-store {j} b Ps (just σ) = added (products (names b) j σ (as-row (names b) j (selected b)) Ps)

sum-mass : Terms j → Block j → Nat
sum-mass Ps b = in-store b Ps (solve (names b) (says b))

pair-mass : Terms j → Block j → Block j → Nat
pair-mass Ps a b = sum-mass Ps (joint a b)

------------------------------------------------------------------------
-- 2. Limits for the mass of a union, by one forest for all terms. Either the terms are added first, or each term has its own
-- limits, and these are added. The second way solves each joint block again for each term.

lower-limit upper-limit : Terms j → Forest n → Family (Block j) n → Nat
lower-limit Ps F = Corrected.corrected joint (sum-mass Ps) (prefixes F)
upper-limit Ps F = Sums.at-most joint (sum-mass Ps) F

lower-by-terms upper-by-terms : Terms j → Forest n → Family (Block j) n → Nat
lower-by-terms Ps F as = added (map (λ P → lower-of P F as) Ps)
upper-by-terms Ps F as = added (map (λ P → upper-of P F as) Ps)

------------------------------------------------------------------------
-- 3. Equal bits. Two terms: both are 0, and both are 1. The weights at a position that has the other bit are 0.

kept : Bool → Pair → Pair
kept false (p , q) = p , 0
kept true  (p , q) = 0 , q

only : Var j → Bool → Table j → Table j
only {suc j} (inl _) b (P , p) = P , kept b p
only {suc j} (inr x) b (P , p) = only x b P , p

where-equal where-different : Var j → Var j → Table j → Terms j
where-equal     x y P = only x false (only y false P) ∷ only x true (only y true P) ∷ []
where-different x y P = only x false (only y true P) ∷ only x true (only y false P) ∷ []

-- Every tuple weighs 1.
ones : (j : Nat) → Table j
ones zero    = tt
ones (suc j) = ones j , (1 , 1)

-- Any weight at all, on one position or more: a term for each choice of bits at all positions but the first
newest : Pair → Table j → Table (suc j)
newest p P = P , p

of-weight : (j : Nat) → (Val (suc j) → Nat) → Terms (suc j)
of-weight zero    f = (tt , (f (tt , false) , f (tt , true))) ∷ []
of-weight (suc j) f = map (newest (1 , 0)) (of-weight j λ v → f (v , false)) ++ map (newest (0 , 1)) (of-weight j λ v → f (v , true))
