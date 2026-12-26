{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24K, closed cases with numbers written by hand, all small cases against a list of all
-- rows, and wrong ways to count.
module CA24K.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (status ; exhausted ; cut)
open import CA13H.Language using (Val ; Var ; Problem ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA13H.Brute using (every ; sift ; passes-all ; same)
open import CA13H.Enumerate using (models)
open import CA13H.Store using (Store ; solve)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA19D.Spec using (Search)
open import CA19D.Controls using (x-is)
open import CA20E.Count using (runtime)
open import CA20E.Controls using (key ; key-distinct)
open import CA21J.Tuples using (Selection ; picked)
open import CA21J.Exact using (now)
open import CA21J.Controls using (seen-x ; common-x ; just-x ; both ; cut-left ; shared)
open import CA24K.Classes
open import CA24K.Exact

------------------------------------------------------------------------
-- 1. Three names a, b and c. The newest is c.

a b c : Var 3
a = inr (inr (inl tt))
b = inr (inl tt)
c = inl tt

⟪_,_⟫ : {w : Nat} → Var w → Var w → Selection w 2
⟪ x , y ⟫ = (tt , x) , y

count : {j : Nat} → Selection 3 j → Problem 3 → Maybe Nat
count {j} s ds = free-classes 3 j s ds

plain : (count ⟪ a , c ⟫ [] ≡ just 2) × (count ⟪ a , a ⟫ [] ≡ just 1) × (count ((⟪ a , b ⟫ , c)) [] ≡ just 3)
plain = refl , refl , refl

-- a and c are equal only through b, which isn't selected.
through-b : (count ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ []) ≡ just 1) × (count ⟪ a , c ⟫ (a ≐ b ∷ []) ≡ just 2)
          × (count ⟪ a , c ⟫ (a ≢ b ∷ b ≢ c ∷ []) ≡ just 1) × (count ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ b is true ∷ []) ≡ just 0)
through-b = refl , refl , refl , refl

-- A preset name adds nothing. If it isn't selected, the number stays.
preset : (count ⟪ a , c ⟫ (a is true ∷ []) ≡ just 1) × (count ⟪ a , c ⟫ (b is true ∷ []) ≡ just 2) × (count ⟪ a , c ⟫ (a is true ∷ c is false ∷ []) ≡ just 0)
preset = refl , refl , refl

-- No coordinate: one empty tuple, or none
no-coordinate : (count {0} tt (a ≐ b ∷ []) ≡ just 0) × (power (just 0) ≡ 1) × (count {0} tt (a is true ∷ a is false ∷ []) ≡ nothing) × (power nothing ≡ 0)
no-coordinate = refl , refl , refl , refl

-- Contradictions, also through a name that isn't selected
contradictory : (count ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ a ≢ c ∷ []) ≡ nothing) × (count ⟪ a , c ⟫ (a ≢ b ∷ b ≢ c ∷ a ≢ c ∷ []) ≡ nothing) × (count ⟪ a , a ⟫ (b ≢ b ∷ []) ≡ nothing)
contradictory = refl , refl , refl

-- CA21J's readout of the free alternative has these numbers.
listed-too : (size (free-tuples 3 2 ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ [])) ≡ 2) × (size (free-tuples 3 2 ⟪ a , c ⟫ (a ≐ b ∷ [])) ≡ 4) × (size (free-tuples 3 2 ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ a ≢ c ∷ [])) ≡ 0)
listed-too = refl , refl , refl

------------------------------------------------------------------------
-- 2. All problems of at most two constraints over three names, and all selections of at most two
-- coordinates, against a list of all eight rows. The list knows no store and no classes.

names : List (Var 3)
names = a ∷ b ∷ c ∷ []

atoms : List (Atom 3)
atoms = each names (λ x → (x is true) ∷ (x is false) ∷ []) ++ each names (λ x → each names (λ y → (x ≐ y) ∷ (x ≢ y) ∷ []))

problems : List (Problem 3)
problems = [] ∷ (map (_∷ []) atoms ++ each atoms (λ p → map (λ q → p ∷ q ∷ []) atoms))

same-tuple : (j : Nat) → Val j → Val j → Bool
same-tuple zero    _       _       = true
same-tuple (suc j) (u , x) (v , y) = same x y && same-tuple j u v

different : (j : Nat) → List (Val j) → Nat
different j []       = 0
different j (v ∷ vs) = if-new (among vs) (different j vs)
  where
  among : List (Val j) → Bool
  among []       = false
  among (u ∷ us) = same-tuple j v u || among us
  if-new : Bool → Nat → Nat
  if-new true  m = m
  if-new false m = suc m

by-rows : (j : Nat) → Selection 3 j → Problem 3 → Nat
by-rows j s ds = different j (map (picked 3 j s) (sift (passes-all 3 ds) (every 3)))

same-number : Nat → Nat → Bool
same-number zero    zero    = true
same-number zero    (suc _) = false
same-number (suc _) zero    = false
same-number (suc m) (suc n) = same-number m n

wrong-at : (j : Nat) → List (Selection 3 j) → ((j : Nat) → Selection 3 j → Problem 3 → Nat) → Nat
wrong-at j ss f = total (λ s → total (λ ds → one (same-number (f j s ds) (by-rows j s ds))) problems) ss
  where
  one : Bool → Nat
  one true  = 0
  one false = 1

ones : List (Selection 3 1)
ones = map (λ x → tt , x) names

pairs : List (Selection 3 2)
pairs = each names (λ x → map (λ y → ⟪ x , y ⟫) names)

by-classes : (j : Nat) → Selection 3 j → Problem 3 → Nat
by-classes j s ds = power (free-classes 3 j s ds)

all-small : (size problems ≡ 601) × (wrong-at 0 (tt ∷ []) by-classes ≡ 0) × (wrong-at 1 ones by-classes ≡ 0) × (wrong-at 2 pairs by-classes ≡ 0)
all-small = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Wrong: a power for the coordinates, or for all free names, selected or not

by-coordinates by-free-names : (j : Nat) → Selection 3 j → Problem 3 → Nat
by-coordinates j s ds = only (solve 3 ds)
  where
  only : Maybe (Store 3) → Nat
  only nothing  = 0
  only (just _) = twice^ j
by-free-names j s ds = every-name (solve 3 ds)
  where
  every-name : Maybe (Store 3) → Nat
  every-name nothing  = 0
  every-name (just σ) = models 3 σ

noticed : (by-coordinates 2 ⟪ a , a ⟫ [] ≡ 4) × (by-free-names 2 ⟪ a , a ⟫ [] ≡ 8) × (by-classes 2 ⟪ a , a ⟫ [] ≡ 2)
noticed = refl , refl , refl

Coordinates-count : Set
Coordinates-count = (j : Nat) (s : Selection 3 j) (ds : Problem 3) → by-coordinates j s ds ≡ size (free-tuples 3 j s ds)
not-coordinates : Coordinates-count → ⊥
not-coordinates h with h 2 ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ [])
... | ()

Free-names-count : Set
Free-names-count = (j : Nat) (s : Selection 3 j) (ds : Problem 3) → by-free-names j s ds ≡ size (free-tuples 3 j s ds)
not-free-names : Free-names-count → ⊥
not-free-names h with h 1 (tt , a) []
... | ()

------------------------------------------------------------------------
-- 4. The real search, on CA21J's programs

shown-now : {j : Nat} → Nat → Selection 3 j → Problem 1 → Search 2 1 → Nat
shown-now {j} f s cs t = size (now 2 1 j key key-distinct s cs t f)

bound : {j : Nat} → Selection 3 j → Problem 1 → Nat
bound {j} s cs = most-tuples 2 1 j s cs

-- Reached at a cut: nothing new can come.
reached : (status (runtime 2 1 key 1 cut-left) ≡ cut) × (shown-now 1 just-x [] cut-left ≡ bound just-x []) × (bound (just-x , seen-x) [] ≡ 2)
        × (shown-now 1 just-x (x-is true) cut-left ≡ bound just-x (x-is true)) × (bound just-x (x-is true) ≡ 1)
reached = refl , refl , refl , refl , refl

-- A program that has fewer tuples than the bound, also when it is done: it shows its common bit
-- x as the caller's x, and the caller's conditions don't say so.
fewer : (status (runtime 2 1 key 9 shared) ≡ exhausted) × (shown-now 9 (just-x , common-x) [] shared ≡ 2) × (bound (just-x , common-x) [] ≡ 4)
fewer = refl , refl , refl

------------------------------------------------------------------------
-- 5. Many names: 64 of them, all selected, free or all equal. No list of rows could be made.

oldest-first : (w : Nat) → Selection w w
oldest-first w = go w (λ x → x)
  where
  go : {u : Nat} (w : Nat) → (Var w → Var u) → Selection u w
  go zero    f = tt
  go (suc w) f = go w (λ x → f (inr x)) , f (inl tt)

chain : (w : Nat) → Problem (suc w)
chain w = go w (λ x → x)
  where
  go : {u : Nat} (w : Nat) → (Var (suc w) → Var u) → Problem u
  go zero    f = []
  go (suc w) f = f (inl tt) ≐ f (inr (inl tt)) ∷ go w (λ x → f (inr x))

wide : (free-classes 64 64 (oldest-first 64) [] ≡ just 64) × (free-classes 64 64 (oldest-first 64) (chain 63) ≡ just 1)
wide = refl , refl
