{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31F, closed cases with numbers written by hand, and the wrong directions.
module CA31F.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13H.Language using (Var ; _is_)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; none ; x-true ; h-true ; unlike ; by-table)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30F.Controls using (one-row ; every)
open import CA30R.Ledger
open import CA30R.Spend using (left ; module Solve)
open import CA31F.Sweep

private variable
  j n : Nat

a b c : Var 3
a = inr (inr (inl tt))
b = inr (inl tt)
c = inl tt

numbers-of : Family (Block j) n → Family Nat n
numbers-of = each tuples

number-of : Family (Block j) n → Var n → Var n → Nat
number-of as u v = tuples (joint (at as u) (at as v))

-- The ledger after these pairs were solved, each with the near sweep, and without
solved-with : Rule → Family (Block j) n → List (Var n × Var n) → Ledger n
solved-with rule as es = from es (fresh (numbers-of as))
  where
  from : List (Var _ × Var _) → Ledger _ → Ledger _
  from []             t = t
  from ((u , v) ∷ es) t = from es (swept rule (numbers-of as) u v (pair-solved t u v (number-of as u v)))

cell-of : Ledger n → Var n → Var n → Nat × Nat
cell-of t u v = low (look t u v) , high (look t u v)

------------------------------------------------------------------------
-- 1. By hand

-- A chain: one row in two rows in all four. Two solves give the third pair.
chain : Family (Block 2) 3
chain = three one-row x-true every

chain-follows : (cell-of (solved-with near-sweep chain ((a , b) ∷ (b , c) ∷ [])) a c ≡ (1 , 1)) × (cell-of (solved-with no-sweep chain ((a , b) ∷ (b , c) ∷ [])) a c ≡ (0 , 1))
chain-follows = refl , refl

-- A pair that shares nothing: x and not x, and one row in x. The last pair is empty too, without a solve.
not-x : Block 2
not-x = two-of (x is false ∷ [])

disjoint : Family (Block 2) 3
disjoint = three one-row x-true not-x

disjoint-follows : (cell-of (solved-with near-sweep disjoint ((a , b) ∷ (b , c) ∷ [])) a c ≡ (0 , 0)) × (cell-of (solved-with no-sweep disjoint ((a , b) ∷ (b , c) ∷ [])) a c ≡ (0 , 1))
disjoint-follows = refl , refl

-- Three images of the same size, and none in another one: nothing follows, and the ledger is as without a sweep.
same-size : (solved-with near-sweep (three x-true h-true unlike) ((a , b) ∷ (b , c) ∷ []) ≡ solved-with no-sweep (three x-true h-true unlike) ((a , b) ∷ (b , c) ∷ []))
          × (cell-of (solved-with near-sweep (three x-true h-true unlike) ((a , b) ∷ (b , c) ∷ [])) a c ≡ (0 , 2))
same-size = refl , refl

-- Three blocks with two images that share nothing. The sweep saves the last of three pairs.
run-of-blocks : Rule → Nat → Family (Block j) n → Limits × Nat
run-of-blocks rule allowed as = by (Swept.run joint tuples as (numbers-of as) rule allowed)
  where
  by : Solve.Run joint tuples as (numbers-of as) → Limits × Nat
  by (Solve.run-of s k) = k , allowed - left s

two-images : (run-of-blocks near-sweep 3 (three x-true not-x x-true) ≡ (from-to 4 4 , 2)) × (run-of-blocks no-sweep 3 (three x-true not-x x-true) ≡ (from-to 4 4 , 3))
two-images = refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose: bounds are passed on without the test that one block lies in the other.

-- The other way. One row lies in x, and x shares a row with the third block, which is x and not h.
-- So the first one would share it too.
x-not-h : Block 2
x-not-h = two-of (x is true ∷ h is false ∷ [])

inside : Family (Block 2) 3
inside = three one-row x-true x-not-h

way-fails : let t = solved-with no-sweep inside ((a , b) ∷ (b , c) ∷ []) in
              (lies-in (numbers-of inside) t a b ≡ true) × ((lies-in (numbers-of inside) t b a ≡ false)
            × ((cell-of (passed-on b a t) a c ≡ (1 , 1)) × ((number-of inside a c ≡ 0) × (cell-of (passed-on a b t) a c ≡ (0 , 1)))))
way-fails = refl , refl , refl , refl , refl

-- By size. x and h have two rows each, and the third block is x again. h would share both rows
-- with it, and the upper limit would be 2, below the lower one. The number is 3.
sizes : Family (Block 2) 3
sizes = three x-true h-true x-true

size-fails : let t = solved-with no-sweep sizes ((a , b) ∷ (a , c) ∷ []) in
               (limits (numbers-of sizes) (passed-on a b t) ≡ from-to 3 2) × ((by-table sizes ≡ 3) × ((lies-in (numbers-of sizes) t a b ≡ false) × (limits (numbers-of sizes) (tries (numbers-of sizes) (near a c) t) ≡ from-to 3 3)))
size-fails = refl , refl , refl , refl
