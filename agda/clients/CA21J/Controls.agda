{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21J, closed runs of `Kics.Runtime.search` with results written by hand, and wrong
-- ways to count tuples. The common bits are CA20E's: which alternative, and x.
module CA21J.Controls where

open import Kics.Base
open import Kics.Bag using (each ; cong)
open import Kics.Runtime using (Outcome ; outcome ; answers ; status ; exhausted ; cut)
open import CA13H.Language using (Val ; Var ; Problem)
open import CA13H.Brute using (same)
open import CA15B.Program using (leaf ; dead ; read)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA19D.Spec using (Search ; Branch ; branch ; skip ; Tagged)
open import CA19D.Controls using (two ; shows-x ; x-is ; free₀ ; free₂ ; follows₁ ; forces₁ ; no-way)
open import CA20E.Count using (runtime ; delivered-now)
open import CA20E.Controls using (key ; key-distinct)
open import CA20E.Readout using (readout-now)
open import CA21J.Tuples
open import CA21J.Exact

-- The alternative bit, x as a common bit, and x as the caller sees it
which common-x seen-x : Var 3
which    = common-bit 2 1 (inl tt)
common-x = common-bit 2 1 (inr (inl tt))
seen-x   = inl tt

just-x just-which : Selection 3 1
just-x     = tt , seen-x
just-which = tt , which

both : Selection 3 2
both = (tt , which) , seen-x

⟨_⟩ : Bool → Val 1
⟨ b ⟩ = tt , b
⟨_∣_⟩ : Bool → Bool → Val 2
⟨ a ∣ b ⟩ = (tt , a) , b

run-of : {j : Nat} → Nat → Selection 3 j → Problem 1 → Search 2 1 → Outcome (Val j)
run-of {j} f s cs t = tuples-now 2 1 j key f s cs t

------------------------------------------------------------------------
-- 1. Both paths show both values of x. The second one has four private extensions of each.

shared : Search 2 1
shared = two free₀ free₂

shared-seen : (run-of 1 just-x [] shared ≡ outcome (⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) exhausted)
             × (run-of 1 just-x (x-is true) shared ≡ outcome (⟨ true ⟩ ∷ []) exhausted)
             × (delivered-now 2 1 key 1 [] shared ≡ 10)
shared-seen = refl , refl , refl

-- As a common bit x has the same values. Two selected bits, and one bit selected twice
shared-others : (run-of 1 (tt , common-x) [] shared ≡ outcome (⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) exhausted)
               × (run-of 1 both [] shared ≡ outcome (⟨ false ∣ false ⟩ ∷ ⟨ true ∣ false ⟩ ∷ ⟨ false ∣ true ⟩ ∷ ⟨ true ∣ true ⟩ ∷ []) exhausted)
               × (run-of 1 (just-x , seen-x) [] shared ≡ outcome (⟨ false ∣ false ⟩ ∷ ⟨ true ∣ true ⟩ ∷ []) exhausted)
shared-others = refl , refl , refl

-- Wrong: the numbers of tuples of each path, added
by-each-path : {j : Nat} → Selection 3 j → Search 2 1 → Nat
by-each-path {j} s t = total (λ z → size (tuples 2 1 j s [] [] (z ∷ []))) (answers (runtime 2 1 key 1 t))

added-up : (by-each-path just-x shared ≡ 4) × (size (answers (run-of 1 just-x [] shared)) ≡ 2)
added-up = refl , refl

Sums : Set
Sums = {j : Nat} (s : Selection 3 j) (t : Search 2 1) → by-each-path s t ≡ size (answers (run-of 1 s [] t))
not-sums : Sums → ⊥
not-sums h with h just-x shared
... | ()

-- Where the selection tells the paths apart, adding would do.
unnoticed : by-each-path both shared ≡ size (answers (run-of 1 both [] shared))
unnoticed = refl

------------------------------------------------------------------------
-- 2. Equal return values on both paths; and a second path that adds nothing

equal-returns : Search 2 1
equal-returns = two free₂ free₂

first-only : {A : Set} → List A → List A
first-only []      = []
first-only (z ∷ _) = z ∷ []

nothing-new : (run-of 1 just-x [] equal-returns ≡ outcome (⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) exhausted)
            × (tuples 2 1 1 just-x [] [] (first-only (answers (runtime 2 1 key 1 (two free₀ forces₁)))) ≡ answers (run-of 1 just-x [] (two free₀ forces₁)))
            × (run-of 1 just-x [] (two forces₁ no-way) ≡ run-of 1 just-x [] (two forces₁ forces₁))
nothing-new = refl , refl , refl

-- No bit selected: is there any completion?
any-at-all : (run-of {0} 1 tt [] shared ≡ outcome (tt ∷ []) exhausted) × (run-of {0} 1 tt [] (two no-way no-way) ≡ outcome [] exhausted)
any-at-all = refl , refl

------------------------------------------------------------------------
-- 3. A witness, from the place of a tuple in the list

-- It has the tuple, and private bits besides.
back : Tagged 2 1
back = fst (fst (exact 2 1 1 key key-distinct just-x (x-is true) (two no-way free₂) 1 ⟨ true ⟩) (inl refl))

back-shows : (tuple-of 2 1 1 just-x back ≡ ⟨ true ⟩) × (fst (snd back) ≡ 2)
back-shows = refl , refl

------------------------------------------------------------------------
-- 4. A cut. The left alternative reads x first, and only it has the alternative bit false.

cut-left : Search 2 1
cut-left = read (inl tt) (read (inr (inl tt)) dead (leaf (shows-x , free₂))) (leaf (shows-x , free₀))

by-fuel : (run-of 0 just-which [] cut-left ≡ outcome [] cut)
        × (run-of 1 just-which [] cut-left ≡ outcome (⟨ true ⟩ ∷ []) cut)
        × (run-of 2 just-which [] cut-left ≡ outcome (⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) exhausted)
by-fuel = refl , refl , refl

-- For x alone the list is already whole at the cut. The status can't know that.
whole-at-cut : (run-of 1 just-x [] cut-left ≡ outcome (⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) cut) × (run-of 2 just-x [] cut-left ≡ outcome (⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []) exhausted)
whole-at-cut = refl , refl

-- Wrong: a tuple that isn't there at a cut isn't there at all.
Absent-for-good : Set
Absent-for-good = (t : Search 2 1) (f g : Nat) → size (answers (run-of (f + g) just-which [] t)) ≡ size (answers (run-of f just-which [] t))
not-for-good : Absent-for-good → ⊥
not-for-good h with h cut-left 1 1
... | ()

------------------------------------------------------------------------
-- 5. Wrong: the first of several equal results, by listing all completions and leaving out
-- repetitions only between neighbours. The two paths are not neighbours.

neighbours : List (Val 1) → List (Val 1)
neighbours []           = []
neighbours (v ∷ [])     = v ∷ []
neighbours (v ∷ u ∷ vs) = by (same (snd v) (snd u)) (neighbours (u ∷ vs))
  where
  by : Bool → List (Val 1) → List (Val 1)
  by true  us = us
  by false us = v ∷ us

listed-first : neighbours (map (tuple-of 2 1 1 just-x) (readout-now 2 1 key key-distinct 1 [] shared)) ≡ ⟨ false ⟩ ∷ ⟨ true ⟩ ∷ ⟨ false ⟩ ∷ ⟨ true ⟩ ∷ []
listed-first = refl
