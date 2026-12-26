{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23F, closed cases with numbers written by hand, and wrong ways to bound refuted.
module CA23F.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut ; search ; status ; answers)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; var ; bit ; _≐_ ; _≠_ ; map)
open import CA14C.Project using (size)
open import CA18D.Word using (length)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA20C.Controls using (x ; y ; z ; xyz ; mixed)
open import CA20D.Account using (account ; waiting)
open import CA23F.Interval
open import CA23F.Truth using (final)

------------------------------------------------------------------------
-- 1. Three blocks that draw x and y. The request also names z, so one solution counts two.

first second : Term 2
first  = var (inl tt)
second = var (inr (inl tt))

xy : Keys 2
xy = x , y , tt

always never both-equal both-true : Plan Nat
always     = block 2 xy [] λ _ → 1
never      = block 2 xy (first ≐ second ∷ first ≠ second ∷ []) λ _ → 1
both-equal = block 2 xy (first ≐ second ∷ []) λ _ → 1                       -- two solutions
both-true  = block 2 xy (first ≐ bit true ∷ second ≐ bit true ∷ []) λ _ → 1  -- one

at-fuels : Plan Nat → List Bounds
at-fuels p = map (λ f → interval 3 xyz f [] p) (0 ∷ 1 ∷ 2 ∷ [])

always-bounds : (at-fuels always ≡ (2 to 8) ∷ (2 to 8) ∷ (8 to 8) ∷ []) × (final 3 xyz [] always ≡ 8)
always-bounds = refl , refl

never-bounds : (at-fuels never ≡ (0 to 0) ∷ (0 to 0) ∷ (0 to 0) ∷ []) × (final 3 xyz [] never ≡ 0)
never-bounds = refl , refl

two-winners : (at-fuels both-equal ≡ (2 to 8) ∷ (2 to 8) ∷ (4 to 4) ∷ []) × (final 3 xyz [] both-equal ≡ 4)
two-winners = refl , refl

-- One question, whatever is paid. A finished block asks none.
questions : map (λ f → asked (account f [] [] both-equal)) (0 ∷ 1 ∷ 2 ∷ []) ≡ 1 ∷ 1 ∷ 0 ∷ []
questions = refl

------------------------------------------------------------------------
-- 2. A block that has a solution, and a prefix of it that has none. With one unit x is paid,
-- so there are two prefixes. Only the one with x true can win.

feasible-block : length (solved 2 [] xy (first ≐ bit true ∷ second ≐ bit true ∷ [])) ≡ 1
feasible-block = refl

prefixes : (length (solved 2 ((x , false) ∷ []) xy (first ≐ bit true ∷ second ≐ bit true ∷ [])) ≡ 0)
         × (length (solved 2 ((x , true) ∷ []) xy (first ≐ bit true ∷ second ≐ bit true ∷ [])) ≡ 1)
prefixes = refl , refl

-- Wrong: each stopped prefix of a block with a solution has one.
halts : List (Kind Nat) → Nat
halts []            = 0
halts (halted ∷ ks) = suc (halts ks)
halts (_ ∷ ks)      = halts ks

one-per-prefix : Nat → Plan Nat → Nat
one-per-prefix f p = halts (map snd (ends f [] (tree p)))

prefix-counts : (one-per-prefix 0 both-true ≡ 1) × (one-per-prefix 1 both-true ≡ 2) × (final 2 xy [] both-true ≡ 1)
prefix-counts = refl , refl , refl

-- With nothing paid it is right. With one unit it promises two winners, and there is one.
prefix-bounds : (interval 2 xy 0 [] both-true ≡ (1 to 4)) × (interval 2 xy 1 [] both-true ≡ (1 to 4)) × (interval 2 xy 2 [] both-true ≡ (1 to 1))
prefix-bounds = refl , refl , refl

------------------------------------------------------------------------
-- 3. Failed, won and stopped blocks in one plan. A stopped split gets no question.
-- At fuel 2 the lower number is the final one, and counts a row that isn't won yet.

mixed-bounds : (map (λ f → interval 3 xyz f [] mixed) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ (0 to 8) ∷ (0 to 4) ∷ (3 to 4) ∷ (3 to 3) ∷ [])
             × (final 3 xyz [] mixed ≡ 3) × (map (λ f → asked (account f [] [] mixed)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ 0 ∷ 0 ∷ 1 ∷ 0 ∷ [])
mixed-bounds = refl , refl , refl

-- Impossible blocks behind a stopped split
hidden : Plan Nat
hidden = split z never never

hidden-bounds : map (λ f → interval 3 xyz f [] hidden) (0 ∷ 1 ∷ []) ≡ (0 to 8) ∷ (0 to 0) ∷ []
hidden-bounds = refl

------------------------------------------------------------------------
-- 4. The numbers say nothing about the search. They can be closed while it is cut.

still-cut : (reported 3 xyz 0 [] never ≡ report (0 to 0) cut) × (status (search 0 [] (tree never)) ≡ cut)
          × (reported 3 xyz 2 [] never ≡ report (0 to 0) exhausted)
still-cut = refl , refl , refl

-- Wrong: a closed interval means that nothing is left to do.
Closed-is-done : Set
Closed-is-done = (f : Nat) (p : Plan Nat) → interval 3 xyz f [] p ≡ (0 to 0) → status (search f [] (tree p)) ≡ exhausted
not-closed-is-done : Closed-is-done → ⊥
not-closed-is-done h with h 0 never refl
... | ()

------------------------------------------------------------------------
-- 5. Repeated and decided keys

twice : Plan Nat
twice = block 2 (x , x , tt) (first ≠ second ∷ []) λ _ → 1

-- One key at two positions can't have two bits, and the store is told so.
repeated : (interval 2 (x , x , tt) 0 [] twice ≡ (0 to 0)) × (interval 3 (x , y , x , tt) 0 [] (block 2 (x , x , tt) [] λ _ → 1) ≡ (2 to 4))
repeated = refl , refl

-- x was decided against the guard, and for it.
preset : (interval 3 xyz 0 ((x , false) ∷ []) both-true ≡ (0 to 0)) × (interval 3 xyz 0 ((x , true) ∷ []) both-true ≡ (2 to 4))
       × (interval 3 xyz 1 ((x , true) ∷ []) both-true ≡ (2 to 2)) × (final 3 xyz ((x , true) ∷ []) both-true ≡ 2)
preset = refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. The request leaves out y. The exhausted interval is above the final number.

uncovered : (interval 1 (x , tt) 2 [] always ≡ (4 to 4)) × (final 1 (x , tt) [] always ≡ 2)
uncovered = refl , refl

------------------------------------------------------------------------
-- 7. A wide block with six of its eight units paid: 64 prefixes, one item and one question

binary : Nat → List Bool
binary zero    = []
binary (suc n) = true ∷ binary n

keys : (n : Nat) → Keys n
keys zero    = tt
keys (suc n) = binary n , keys n

wide : Plan Nat
wide = block 8 (keys 8) [] λ _ → 1

wide-questions : (length (waiting (account 6 [] [] wide)) ≡ 1) × (asked (account 6 [] [] wide) ≡ 1) × (one-per-prefix 6 wide ≡ 64)
wide-questions = refl , refl , refl
