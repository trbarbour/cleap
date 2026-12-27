{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27F, closed cases with numbers written by hand, all small pairs of blocks against
-- tables of all rows, and wrong ways to count.
module CA27F.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Brute using (every ; sift ; passes-all)
open import CA13H.Language using (Val ; Var ; Problem ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (free-classes)
open import CA24K.Controls using (same-tuple ; same-number)
open import CA27F.Union

-- Two names: x is the older one, h the newer one.
x h : Var 2
x = inr (inl tt)
h = inl tt

-- One block of two names that shows x, and one that shows both
one-of : Problem 2 → Block 1
one-of = block 2 (tt , x)

two-of : Problem 2 → Block 2
two-of = block 2 ((tt , x) , h)

numbers : {j : Nat} → Block j → Block j → List Nat
numbers a b = tuples a ∷ tuples b ∷ in-both a b ∷ in-either a b ∷ []

------------------------------------------------------------------------
-- 1. By hand: the first block, the second, both, either

-- The hidden bits must be 1 here and 0 there. They are two different names, so both blocks
-- show 0 and 1.
hidden-conflict : numbers (one-of (h is true ∷ [])) (one-of (h is false ∷ [])) ≡ 2 ∷ 2 ∷ 2 ∷ 2 ∷ []
hidden-conflict = refl

-- The hidden bit ties the visible one, to 1 here and to 0 there: nothing in common.
apart : (numbers (one-of (x ≐ h ∷ h is true ∷ [])) (one-of (x ≐ h ∷ h is false ∷ [])) ≡ 1 ∷ 1 ∷ 0 ∷ 2 ∷ [])
      × (numbers (two-of (x ≐ h ∷ [])) (two-of (x ≢ h ∷ [])) ≡ 2 ∷ 2 ∷ 0 ∷ 4 ∷ [])
apart = refl , refl

-- Some in common: x is 1, and the two are equal; and one block inside the other
in-common : (numbers (two-of (x is true ∷ [])) (two-of (x ≐ h ∷ [])) ≡ 2 ∷ 2 ∷ 1 ∷ 3 ∷ []) × (numbers (two-of []) (two-of (x is true ∷ [])) ≡ 4 ∷ 2 ∷ 2 ∷ 4 ∷ [])
in-common = refl , refl

-- The same two tuples, with 1 row for each on the left and 8 on the right
unequal-rows : numbers (block 1 (tt , inl tt) []) (block 4 (tt , inr (inr (inr (inl tt)))) []) ≡ 2 ∷ 2 ∷ 2 ∷ 2 ∷ []
unequal-rows = refl

-- One block contradicts itself, or both do; and no selected name: one empty tuple, or none
empty-block : (numbers (one-of (h is true ∷ h is false ∷ [])) (one-of []) ≡ 0 ∷ 2 ∷ 0 ∷ 2 ∷ []) × (numbers (one-of (x ≢ x ∷ [])) (one-of (h ≢ h ∷ [])) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])
empty-block = refl , refl

nothing-shown : (numbers (block 1 tt []) (block 0 tt []) ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) × (numbers (block 1 tt (inl tt ≢ inl tt ∷ [])) (block 0 tt []) ≡ 0 ∷ 1 ∷ 0 ∷ 1 ∷ [])
nothing-shown = refl , refl

-- A name selected twice shows 00 and 11 only. Beside all four there are two in common.
twice : numbers (block 1 ((tt , inl tt) , inl tt) []) (two-of []) ≡ 2 ∷ 4 ∷ 2 ∷ 4 ∷ []
twice = refl

-- The interface is ordered: the same block with its two positions exchanged is another one.
exchanged : numbers (block 2 ((tt , x) , h) (x is true ∷ h is false ∷ [])) (block 2 ((tt , h) , x) (x is true ∷ h is false ∷ [])) ≡ 1 ∷ 1 ∷ 0 ∷ 2 ∷ []
exchanged = refl

-- The joint block is a block, so three can be joined: a = b, b = c and a ≠ c together, and
-- the first two alone
a b c : Var 3
a = inr (inr (inl tt))
b = inr (inl tt)
c = inl tt

abc : Selection 3 3
abc = ((tt , a) , b) , c

three : (in-both (joint (block 3 abc (a ≐ b ∷ [])) (block 3 abc (b ≐ c ∷ []))) (block 3 abc (a ≢ c ∷ [])) ≡ 0)
      × (in-both (joint (block 3 abc (a ≐ b ∷ [])) (block 3 abc (b ≐ c ∷ []))) (block 3 abc []) ≡ 2)
three = refl , refl

-- 32 names on each side, all selected: 2^32 and 2^32 tuples, half of them in common
all-names : (w : Nat) → Selection w w
all-names zero    = tt
all-names (suc w) = moved inr w (all-names w) , inl tt

wide : numbers (block 32 (all-names 32) (inl tt is true ∷ [])) (block 32 (all-names 32) (inr (inl tt) is false ∷ [])) ≡ 2147483648 ∷ 2147483648 ∷ 1073741824 ∷ 3221225472 ∷ []
wide = refl

------------------------------------------------------------------------
-- 2. All pairs of blocks of two names, with at most one condition and one or two positions.
-- The table goes through the four rows of each block. It knows no store and no classes.

names-of : List (Var 2)
names-of = x ∷ h ∷ []

atoms : List (Atom 2)
atoms = each names-of (λ x → (x is true) ∷ (x is false) ∷ []) ++ each names-of (λ x → each names-of (λ y → (x ≐ y) ∷ (x ≢ y) ∷ []))

blocks : (j : Nat) → List (Selection 2 j) → List (Block j)
blocks j ss = each ss (λ s → map (block 2 s) ([] ∷ map (_∷ []) atoms))

ones : List (Selection 2 1)
ones = map (tt ,_) names-of

pairs : List (Selection 2 2)
pairs = each ones (λ s → map (s ,_) names-of)

among : (j : Nat) → Val j → List (Val j) → Bool
among j v []       = false
among j v (u ∷ us) = same-tuple j v u || among j v us

table : (j : Nat) → Block j → List (Val j)
table j (block w s ds) = map (picked w j s) (sift (passes-all w ds) (every w))

different : (j : Nat) → List (Val j) → Nat
different j []       = 0
different j (v ∷ vs) = if-new (among j v vs) (different j vs)
  where
  if-new : Bool → Nat → Nat
  if-new true  m = m
  if-new false m = suc m

by-table : (j : Nat) → Block j → Block j → Nat
by-table j a b = different j (table j a ++ table j b)

common-by-table : (j : Nat) → Block j → Block j → Nat
common-by-table j a b = different j (sift (λ v → among j v (table j b)) (table j a))

wrong-at : (j : Nat) → List (Selection 2 j) → (f g : Block j → Block j → Nat) → Nat
wrong-at j ss f g = total (λ l → total (λ r → one (same-number (f l r) (g l r))) (blocks j ss)) (blocks j ss)
  where
  one : Bool → Nat
  one true  = 0
  one false = 1

all-small : (size (blocks 1 ones) ≡ 26) × (size (blocks 2 pairs) ≡ 52)
          × (wrong-at 1 ones in-either (by-table 1) ≡ 0) × (wrong-at 1 ones in-both (common-by-table 1) ≡ 0)
          × (wrong-at 2 pairs in-either (by-table 2) ≡ 0) × (wrong-at 2 pairs in-both (common-by-table 2) ≡ 0)
all-small = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Wrong: the two blocks with the same names, so that a hidden name of one is a name of the
-- other; and the two numbers just added

unrenamed : {j : Nat} (w : Nat) (s t : Selection w j) (cs ds : Problem w) → Nat
unrenamed {j} w s t cs ds = power-or-none (free-classes w j s (equations w j s t ++ (cs ++ ds)))

Names-may-be-shared : Set
Names-may-be-shared = (cs ds : Problem 2) → unrenamed 2 (tt , x) (tt , x) cs ds ≡ in-both (one-of cs) (one-of ds)
not-shared-names : Names-may-be-shared → ⊥
not-shared-names k with k (h is true ∷ []) (h is false ∷ [])
... | ()

-- With the hidden bit asked for on one side only it is right.
shared-names-neighbour : unrenamed 2 (tt , x) (tt , x) (h is true ∷ []) [] ≡ in-both (one-of (h is true ∷ [])) (one-of [])
shared-names-neighbour = refl

Numbers-may-be-added : Set
Numbers-may-be-added = (a b : Block 1) → tuples a + tuples b ≡ by-table 1 a b
not-added : Numbers-may-be-added → ⊥
not-added k with k (one-of (h is true ∷ [])) (one-of (h is false ∷ []))
... | ()

added-neighbour : tuples (one-of (x is true ∷ [])) + tuples (one-of (x is false ∷ [])) ≡ by-table 1 (one-of (x is true ∷ [])) (one-of (x is false ∷ []))
added-neighbour = refl
