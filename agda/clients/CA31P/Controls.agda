{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31P, closed cases with numbers written by hand: good hints, bad ones, and what goes wrong
-- if a hint counts as knowledge.
module CA31P.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; Atom ; _is_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (three ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (left ; module Solve)
open import CA31P.Hints

private variable
  j n : Nat

numbers-of : Family (Block j) n → Family Nat n
numbers-of = each tuples

told : {as : Family (Block j) n} → Nat → Solve.Run joint tuples as (numbers-of as) → Limits × Nat
told allowed (Solve.run-of s k) = k , allowed - left s

-- The limits, and how many were solved
seen : Hints n → Nat → Family (Block j) n → Limits × Nat
seen hs allowed as = told {as = as} allowed (Hinted.hinted joint tuples as (numbers-of as) hs allowed)

without : Nat → Family (Block j) n → Limits × Nat
without allowed as = told {as = as} allowed (Solve.run joint tuples as (numbers-of as) allowed)

------------------------------------------------------------------------
-- 1. A path of three blocks with 2 rows each. The bits x, y, z count in unary: 000, 001, 011, 111.
-- Each block has two neighbouring counts, so neighbours share one row.

unary : List (Var 3 × Bool) → Block 3
unary cs = block 3 (((tt , inr (inr (inl tt))) , inr (inl tt)) , inl tt) (said cs)
  where
  one : Var 3 × Bool → Atom 3
  one (v , true)  = v is true
  one (v , false) = v is false
  said : List (Var 3 × Bool) → List (Atom 3)
  said []       = []
  said (c ∷ cs) = one c ∷ said cs

x y z : Var 3
x = inr (inr (inl tt))
y = inr (inl tt)
z = inl tt

-- 000 and 001, 001 and 011, 011 and 111
p q r : Block 3
p = unary ((x , false) ∷ (y , false) ∷ [])
q = unary ((x , false) ∷ (z , true) ∷ [])
r = unary ((y , true) ∷ (z , true) ∷ [])

-- In order, and with the first two blocks changed
path other-path : Family (Block 3) 3
path       = three p q r
other-path = three q p r

a b c : Var 3
a = inr (inr (inl tt))
b = inr (inl tt)
c = inl tt

in-order : Hints 3
in-order = adjacent (a ∷ b ∷ c ∷ [])

-- The number is 4. Two solves of neighbours give the upper limit 4. CA30R asks one block with each
-- other one first, here the last, and one of its two solves finds nothing.
good-hints : (seen in-order 2 path ≡ (from-to 3 4 , 2)) × ((without 2 path ≡ (from-to 3 5 , 2)) × (by-table path ≡ 4))
good-hints = refl , refl , refl

-- The same names for the changed family are wrong neighbours, and the upper limit stays higher. The right order is b, a, c.
changed-order : (seen in-order 2 other-path ≡ (from-to 4 5 , 2)) × (seen (adjacent (b ∷ a ∷ c ∷ [])) 2 other-path ≡ (from-to 3 4 , 2))
changed-order = refl , refl

-- Twice, reversed, and a block with itself: nothing is paid for these.
again : (seen ((a , b) ∷ (a , b) ∷ (b , a) ∷ (a , a) ∷ (b , c) ∷ []) 2 path ≡ seen in-order 2 path) × (seen ((a , b) ∷ (b , a) ∷ (a , a) ∷ []) 1 path ≡ seen ((a , b) ∷ []) 1 path)
again = refl , refl

-- No hints, and all solves: the number is known after the same three pairs.
none-given : (seen [] 3 path ≡ (from-to 4 4 , 3)) × (seen in-order 3 path ≡ (from-to 4 4 , 3))
none-given = refl , refl

-- Images of the same size that share nothing: every order is as good, and all pairs are needed.
apart : Family (Block 3) 3
apart = three (unary ((x , false) ∷ (y , false) ∷ [])) (unary ((x , false) ∷ (y , true) ∷ [])) (unary ((x , true) ∷ (y , false) ∷ []))

nothing-shared : (seen in-order 2 apart ≡ (from-to 4 6 , 2)) × ((without 2 apart ≡ (from-to 4 6 , 2)) × (seen in-order 3 apart ≡ (from-to 6 6 , 3)))
nothing-shared = refl , refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose: a hint is taken for knowledge. The caller says that p and r share as much as
-- they can, 2. The upper limit is then below the number.

trusted : Hints 3 → Family (Block 3) 3 → Limits
trusted hs as = limits (numbers-of as) (from hs (fresh (numbers-of as)))
  where
  from : Hints 3 → Ledger 3 → Ledger 3
  from []             t = t
  from ((u , v) ∷ hs) t = from hs (pair-solved t u v (high (look t u v)))

trust-fails : (highest (trusted ((a , c) ∷ (b , c) ∷ []) path) ≡ 2) × ((by-table path ≡ 4) × (seen ((a , c) ∷ (b , c) ∷ []) 2 path ≡ (from-to 3 5 , 2)))
trust-fails = refl , refl , refl
