{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33G, closed cases with masses written by hand: two equal bits, terms that overlap, a hidden name that has two
-- rows for each tuple, and limits where it matters whether terms are added first.
module CA33G.Controls where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import CA13H.Language using (Val ; Var ; _is_ ; _≐_ ; _≢_)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; one-of ; two-of)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Controls using (x-true ; h-true)
open import CA29D.Forest using (Family ; Forest)
open import CA29D.OfBlocks using (union-of)
open import CA29F.Weights using (Table)
open import CA30D.Controls using (four ; chain₄)
open import CA31G.OfBlocks using (mass)
open import CA32G.Controls using (table ; first-only ; diagonal ; no-table)
open import CA32G.Product using (weigh)
open import CA33G.Sum

-- The two positions
first second : Var 2
first  = inr (inl tt)
second = inl tt

------------------------------------------------------------------------
-- 1. EQUAL BITS, CA32G's weight that has no table. Two terms: 00 and 11.
diagonal-terms : where-equal first second (ones 2) ≡ ((tt , (1 , 0)) , (1 , 0)) ∷ ((tt , (0 , 1)) , (0 , 1)) ∷ []
diagonal-terms = refl

two-are-enough : (v : Val 2) → weighs 2 (where-equal first second (ones 2)) v ≡ diagonal v
two-are-enough ((_ , false) , false) = refl
two-are-enough ((_ , false) , true)  = refl
two-are-enough ((_ , true)  , false) = refl
two-are-enough ((_ , true)  , true)  = refl

one-is-not : (P : Table 2) → ((v : Val 2) → weighs 2 (P ∷ []) v ≡ diagonal v) → ⊥
one-is-not P e = no-table P λ v → trans (sym (add-zero (weigh 2 P v))) (e v)
  where
  add-zero : (a : Nat) → a + 0 ≡ a
  add-zero zero    = refl
  add-zero (suc a) = one-more (add-zero a)
    where
    one-more : {a b : Nat} → a ≡ b → suc a ≡ suc b
    one-more refl = refl

-- With CA32G's table, 2 and 3 for the first position, 5 and 7 for the second: 2 * 5 + 3 * 7 on all tuples, and nothing where the bits differ.
-- Different bits have 2 * 7 + 3 * 5, and both together all 60.
weighted : (sum-mass (where-equal first second table) (two-of []) ≡ 31) × ((sum-mass (where-equal first second table) (two-of (x ≢ h ∷ [])) ≡ 0)
         × ((sum-mass (where-different first second table) (two-of []) ≡ 29) × (sum-mass (where-equal first second table ++ where-different first second table) (two-of []) ≡ 60)))
weighted = refl , (refl , (refl , refl))

-- A position is always equal to itself.
itself : sum-mass (where-equal first first table) (two-of []) ≡ 60
itself = refl

------------------------------------------------------------------------
-- 2. OVERLAPPING TERMS ADD. `The first bit is 1` and `the second bit is 1`, each with the weight 1. The tuple 11 is in both, and weighs 2. The union of
-- the two has three tuples, and the sum is 4.
one-or-other : Terms 2
one-or-other = only first true (ones 2) ∷ only second true (ones 2) ∷ []

either : Val 2 → Nat
either ((_ , false) , false) = 0
either _                     = 1

in-both : (weighs 2 one-or-other ((tt , true) , true) ≡ 2) × ((sum-mass one-or-other (two-of []) ≡ 4) × (mass either (two-of []) ≡ 3))
in-both = refl , (refl , refl)

-- The union as a sum: three terms that don't overlap, or two, the first bit, and the second one where the first is 0
without-overlap : (sum-mass (only first true (ones 2) ∷ only first false (only second true (ones 2)) ∷ []) (two-of []) ≡ 3) × (sum-mass (of-weight 1 either) (two-of []) ≡ 3)
without-overlap = refl , refl

-- The same table twice, and no table at all
twice-and-none : (sum-mass (table ∷ table ∷ []) (two-of []) ≡ 120) × (sum-mass [] (two-of []) ≡ 0)
twice-and-none = refl , refl

------------------------------------------------------------------------
-- 3. NO MULTIPLICITY. One position and a hidden name: four rows and two tuples. Each tuple counts once in each term: 2 + 3, and 2 + 3 again. Rows would give 20.
hidden : (sum-mass (first-only ∷ first-only ∷ []) (one-of []) ≡ 10) × ((sum-mass (first-only ∷ first-only ∷ []) (block 1 (tt , inl tt) []) ≡ 10) × (tuples (one-of []) ≡ 2))
hidden = refl , (refl , refl)

-- Where the names are shown the four rows are four tuples.
shown-instead : sum-mass ((first-only , (1 , 1)) ∷ (first-only , (1 , 1)) ∷ []) (two-of []) ≡ 20
shown-instead = refl

------------------------------------------------------------------------
-- 4. LIMITS for four blocks that take turns, x is 1 and h is 1. Their union has 01, 10 and 11.
turns : Family (Block 2) 4
turns = four x-true h-true x-true h-true

both-ways : Terms 2 → List Nat
both-ways Ps = lower-limit Ps chain₄ turns ∷ lower-by-terms Ps chain₄ turns ∷ total (weighs 2 Ps) (fst (union-of turns)) ∷ upper-limit Ps chain₄ turns ∷ upper-by-terms Ps chain₄ turns ∷ []

-- With equal bits only 11 counts, 21. It is in every block, and three edges are taken off.
equal-alone : both-ways (where-equal first second table) ≡ 21 ∷ 21 ∷ 21 ∷ 21 ∷ 21 ∷ []
equal-alone = refl

-- The lower limit can lose by adding first. Four blocks show 11, one shows 01, and no block stands below another. By `the first bit is 1` the
-- limit is 4 - 6, so 0, and by `the first bit is 0` it is 1. Added first it is 5 - 6. The upper limits agree.
apart : Family (Block 2) 5
apart = four both-1 both-1 both-1 both-1 , two-of (x is false ∷ h is true ∷ [])
  where
  both-1 : Block 2
  both-1 = two-of (x is true ∷ h is true ∷ [])

no-edges : Forest 5
no-edges = ((((tt , nothing) , nothing) , nothing) , nothing) , nothing

by-first : Terms 2
by-first = only first true (ones 2) ∷ only first false (ones 2) ∷ []

terms-first : (lower-limit by-first no-edges apart ≡ 0) × ((lower-by-terms by-first no-edges apart ≡ 1)
            × ((total (weighs 2 by-first) (fst (union-of apart)) ≡ 2) × ((upper-limit by-first no-edges apart ≡ 5) × (upper-by-terms by-first no-edges apart ≡ 5))))
terms-first = refl , (refl , (refl , (refl , refl)))
