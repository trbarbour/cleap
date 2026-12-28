{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30F, closed cases with numbers written by hand, and a wrong shortcut.
module CA30F.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA13H.Language using (Problem ; _is_)
open import CA18H.Lists using (total)
open import CA24K.Controls using (same-number)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA28P.Three
open import CA29E.Controls using (none ; x-true ; h-true ; unlike ; alike)
open import CA30F.Plan

private variable
  j : Nat

-- The seven numbers, the union, and how many of the seven were solved
seen : Block j → Block j → Block j → Numbers × (Nat × Nat)
seen a b c = nested a b c , in-any-nested a b c , solves (nested a b c)

one-row every : Block 2
one-row = two-of (x is true ∷ h is true ∷ [])
every   = two-of []

------------------------------------------------------------------------
-- 1. One block lies strictly in another one, in all six directions. The third block lies in
-- neither, and neither in it. The triple isn't solved.

three-of : Problem 3 → Block 3
three-of = block 3 (((tt , inr (inr (inl tt))) , inr (inl tt)) , inl tt)

inner outer other : Block 3
inner = three-of (inl tt is true ∷ inr (inl tt) is true ∷ [])
outer = three-of (inl tt is true ∷ [])
other = three-of (inr (inr (inl tt)) is true ∷ [])

six-directions : (seen inner outer other ≡ (numbers 2 4 4 2 1 2 1 , 6 , 6)) × ((seen outer inner other ≡ (numbers 4 2 4 2 2 1 1 , 6 , 6)) × ((seen inner other outer ≡ (numbers 2 4 4 1 2 2 1 , 6 , 6))
               × ((seen outer other inner ≡ (numbers 4 4 2 2 2 1 1 , 6 , 6)) × ((seen other inner outer ≡ (numbers 4 2 4 1 2 2 1 , 6 , 6)) × (seen other outer inner ≡ (numbers 4 4 2 2 1 2 1 , 6 , 6))))))
six-directions = refl , refl , refl , refl , refl , refl

-- A chain, by where its middle one stands. If it is the first block, the last pair follows.
chains : (seen x-true one-row every ≡ (numbers 2 1 4 1 2 1 1 , 4 , 5)) × ((seen x-true every one-row ≡ (numbers 2 4 1 2 1 1 1 , 4 , 5)) × (seen one-row x-true every ≡ (numbers 1 2 4 1 1 2 1 , 4 , 6)))
chains = refl , refl , refl

-- Equal images: if one of them is the first block, the last pair follows as well.
equal-images : (seen x-true x-true x-true ≡ (numbers 2 2 2 2 2 2 2 , 2 , 5)) × ((seen x-true x-true h-true ≡ (numbers 2 2 2 2 1 1 1 , 3 , 5)) × ((seen x-true h-true x-true ≡ (numbers 2 2 2 1 2 1 1 , 3 , 5)) × (seen h-true x-true x-true ≡ (numbers 2 2 2 1 1 2 1 , 3 , 6))))
equal-images = refl , refl , refl , refl

-- Empty blocks, as in CA29E
empty-blocks : (seen none x-true h-true ≡ (numbers 0 2 2 0 0 1 0 , 3 , 4)) × ((seen x-true none h-true ≡ (numbers 2 0 2 0 1 0 0 , 3 , 4)) × (seen none none none ≡ (numbers 0 0 0 0 0 0 0 , 0 , 3)))
empty-blocks = refl , refl , refl

-- Three images of the same size, none within another: all seven are solved, and the triple is empty or isn't.
same-size : (seen x-true h-true unlike ≡ (numbers 2 2 2 1 1 1 0 , 3 , 7)) × (seen x-true h-true alike ≡ (numbers 2 2 2 1 1 1 1 , 4 , 7))
same-size = refl , refl

-- All triples of CA28P's thirteen blocks, 2,197
wrong-count : Nat
wrong-count = total (λ a → total (λ b → total (λ c → one (same-number (in-any-nested a b c) (in-any a b c))) small) small) small
  where
  one : Bool → Nat
  one true  = 0
  one false = 1

all-small : wrong-count ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 2. Wrong on purpose: two blocks with the same number of tuples are taken for the same.

by-size : Block j → Block j → Block j → Nat
by-size a b c = by (tuples a == tuples b)
  where
  by : Bool → Nat
  by true  = tuples (joint a c)
  by false = tuples (triple a b c)

size-fails : (by-size x-true h-true unlike ≡ 1) × (tuples (triple x-true h-true unlike) ≡ 0)
size-fails = refl , refl

size-neighbour : by-size x-true x-true unlike ≡ tuples (triple x-true x-true unlike)
size-neighbour = refl
