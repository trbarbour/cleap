{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D, closed cases with numbers written by hand, small families with every allowance,
-- two families that no rule can tell apart by these numbers, and wrong ways to use a triple.
module CA31D.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13H.Language using (Var ; _is_ ; _≢_)
open import CA18H.Lists using (total)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; none ; x-true ; h-true ; unlike ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30E.Plan using (Plan ; parts)
open import CA30R.Controls using (one)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; left ; module Solve) renaming (module Blocks to Before)
open import CA31D.Two

private variable
  j n : Nat

record Seen : Set where
  constructor seen
  field
    before after : Limits    -- CA30R's, and those of this step
    pairs-solved triples-more : Nat    -- by CA30R's way, and by this step

with-solves : Nat → Family (Block j) n → Seen
with-solves allowed as = by (Both.solve joint tuples as (each tuples as) allowed)
  where
  by : _ → Seen
  by (Both.result u (Solve.run-of s k)) = seen (Before.bounded allowed as) k (allowed - u) (u - left s)

------------------------------------------------------------------------
-- 1. By hand

no-blocks : (Blocks.tighter {j = 2} 3 tt ≡ from-to 0 0) × (Blocks.tighter 3 (tt , x-true) ≡ from-to 2 2)
no-blocks = refl , refl

-- Each two share one tuple, and no tuple is in all three. The last one shares two tuples with
-- the others, one with each. A forest can take off only one of them.
triangle : (with-solves 3 (three x-true h-true unlike) ≡ seen (from-to 3 4) (from-to 3 4) 3 0)
         × (with-solves 4 (three x-true h-true unlike) ≡ seen (from-to 3 4) (from-to 3 3) 4 0)
triangle = refl , refl

-- Of three bits, each block says that one is 1. Without the triple two of them take off no more
-- than one does. With it they take off one more.
bits : Family (Block 3) 3
bits = three (one (inr (inr (inl tt)))) (one (inr (inl tt))) (one (inl tt))

three-bits : (with-solves 0 bits ≡ seen (from-to 4 12) (from-to 4 12) 0 0) × (with-solves 3 bits ≡ seen (from-to 6 8) (from-to 6 8) 3 0) × (with-solves 4 bits ≡ seen (from-to 7 8) (from-to 7 7) 4 0)
three-bits = refl , refl , refl

-- An empty block among the others takes part in nothing.
one-empty : with-solves 3 (three x-true none h-true) ≡ seen (from-to 3 3) (from-to 3 3) 1 0
one-empty = refl

------------------------------------------------------------------------
-- 2. A limit of what these numbers say. Three bits a, b, c, and four blocks: a is 1, a and b
-- differ, b and c differ, and c is 1, or 0 in the other family. Each block has 4 tuples, each
-- two share 2, and each three share 1. In the first family 0 0 0 is in no block, and the number
-- is 7. In the second it is 8. (With four bits x, y, z, w for what the blocks say, the first
-- family is the rows with an even sum, and the second one those with an odd sum.)

private
  a b c : Var 3
  a = inr (inr (inl tt))
  b = inr (inl tt)
  c = inl tt

  says : _ → Block 3
  says p = block 3 (((tt , a) , b) , c) (p ∷ [])

even-sum odd-sum : Family (Block 3) 4
even-sum = (((tt , says (a is true)) , says (a ≢ b)) , says (b ≢ c)) , says (c is true)
odd-sum  = (((tt , says (a is true)) , says (a ≢ b)) , says (b ≢ c)) , says (c is false)

all-pairs all-triples : Family (Block j) n → List Nat
all-pairs {n = zero}  _        = []
all-pairs {n = suc n} (as , x) = with-x as (all-pairs as)
  where
  with-x : {m : Nat} → Family _ m → List Nat → List Nat
  with-x {zero}  _        ns = ns
  with-x {suc m} (as , a) ns = tuples (joint a x) ∷ with-x as ns
all-triples {n = zero}  _        = []
all-triples {n = suc n} (as , x) = with-x as (all-triples as)
  where
  with-x : {m : Nat} → Family _ m → List Nat → List Nat
  with-x {zero}  _        ns = ns
  with-x {suc m} (as , b) ns = with-both as (with-x as ns)
    where
    with-both : {m : Nat} → Family _ m → List Nat → List Nat
    with-both {zero}  _        ns = ns
    with-both {suc m} (as , a) ns = tuples (joint (joint a b) x) ∷ with-both as ns

same-numbers : (each tuples even-sum ≡ each tuples odd-sum) × ((all-pairs even-sum ≡ all-pairs odd-sum) × (all-triples even-sum ≡ all-triples odd-sum))
             × ((all-pairs even-sum ≡ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ 2 ∷ []) × (all-triples even-sum ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []))
same-numbers = refl , (refl , refl) , (refl , refl)

two-numbers : (by-table even-sum ≡ 7) × (by-table odd-sum ≡ 8)
two-numbers = refl , refl

undecided : (Blocks.tighter 10 even-sum ≡ from-to 7 8) × (Blocks.tighter 10 odd-sum ≡ from-to 7 8)
undecided = refl , refl

------------------------------------------------------------------------
-- 3. All 2,197 triples of CA28P's thirteen blocks. With 0 to 3 solves the number is between the
-- limits, and with 4 the upper limit is the number.

private
  outside : Nat → Limits → Nat
  outside u (from-to l h) with u < l | h < u
  ... | false | false = 0
  ... | _     | _     = 1

  apart : Nat → Nat → Nat
  apart m n = (m - n) + (n - m)

  wrong-in : Family (Block j) n → Nat
  wrong-in as = by (by-table as)
    where
    by : Nat → Nat
    by u = outside u (Blocks.tighter 0 as) + (outside u (Blocks.tighter 1 as) + (outside u (Blocks.tighter 2 as) + (outside u (Blocks.tighter 3 as) + apart u (highest (Blocks.tighter 4 as)))))

all-small : total (λ a → total (λ b → total (λ c → wrong-in (three a b c)) small) small) small ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 4. Wrong on purpose

module _ (as : Family (Block j) 3) where
  private
    N = each tuples as
    t = Solve.solved joint tuples as N (Solve.solved joint tuples as N (Solve.solved joint tuples as N (fresh N) (pair a b)) (pair a c)) (pair b c)
    -- The order given, without a forest
    P : Plan 0 3
    P = (inr (inr (inl tt)) , nothing) , ((inr (inl tt) , nothing) , ((inl tt , nothing) , tt))

  -- The pairs are solved, and the triple gets this number.
  triple-is : Nat → Nat
  triple-is v = highest (two-limits N (triple-solved t a b c v) P)

  -- The pairs are solved, and nothing is known of the triple.
  triple-unknown : Nat
  triple-unknown = highest (two-limits N t P)

  -- What is certain of the triple. It is a LOW number, right for CA30R's lower limit.
  triple-certain : Nat
  triple-certain = certain N t a b c

  -- Each earlier block is taken off, and no triple is added.
  summed : Nat
  summed = parts N - ((low (look t a b) + low (look t a c)) + low (look t b c))

low-triple-fails : (triple-certain bits ≡ 0) × ((triple-is bits (triple-certain bits) ≡ 6) × (by-table bits ≡ 7)) × ((triple-is bits 1 ≡ 7) × (triple-unknown bits ≡ 8))
low-triple-fails = refl , (refl , refl) , (refl , refl)

summed-fails : (summed (three x-true x-true x-true) ≡ 0) × (by-table (three x-true x-true x-true) ≡ 2) × (triple-unknown (three x-true x-true x-true) ≡ 2)
summed-fails = refl , refl , refl
