{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30F, the part that runs: CA28P's seven numbers for three blocks, where a number that
-- follows from smaller ones isn't solved. CA29E skips what is empty. Here a second reason is
-- used. If a pair has as many tuples as one of its blocks, that block lies in the other one.
-- Then the triple is the pair of the smaller block and the third one.
--
-- Two blocks of the same size say nothing. Only a pair that was solved does. No proof is here.
module CA30F.Plan where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Three using (Numbers ; numbers ; triple ; any-of)

private variable
  j : Nat

-- Nothing is said if the number doesn't follow.
Known : Set
Known = Maybe Nat

if-same_and_then_else_ : Nat → Nat → Nat → Known → Known
if-same m and n then k else r = by (m == n)
  where
  by : Bool → Known
  by true  = just k
  by false = r

-- A pair, from the numbers of its blocks
pair-known : Nat → Nat → Known
pair-known n m = if-same n and 0 then 0 else (if-same m and 0 then 0 else nothing)

-- The last pair, once the first block was solved with both others. The first two lines are for
-- a first block that shows the same as the second, or as the third. The other two go through
-- the first block: what lies in it lies in every block that it lies in.
last-known : (n₁ n₂ n₃ n₁₂ n₁₃ : Nat) → Known
last-known n₁ n₂ n₃ n₁₂ n₁₃ = by (n₁₂ == n₁) (n₁₂ == n₂) (n₁₃ == n₁) (n₁₃ == n₃)
  where
  by : (₁in₂ ₂in₁ ₁in₃ ₃in₁ : Bool) → Known
  by true  true  _     _     = just n₁₃
  by _     _     true  true  = just n₁₂
  by _     true  true  _     = just n₂
  by true  _     _     true  = just n₃
  by _     _     _     _     = pair-known n₂ n₃

-- The triple, from the numbers of the blocks and pairs
triple-known : (n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ : Nat) → Known
triple-known n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ =
  if-same n₁₂ and 0  then 0   else (if-same n₁₃ and 0  then 0   else (if-same n₂₃ and 0  then 0   else
  (if-same n₁₂ and n₁ then n₁₃ else (if-same n₁₂ and n₂ then n₂₃ else
  (if-same n₁₃ and n₁ then n₁₂ else (if-same n₁₃ and n₃ then n₂₃ else
  (if-same n₂₃ and n₂ then n₁₂ else (if-same n₂₃ and n₃ then n₁₃ else nothing))))))))

or-solve : Known → Block j → Nat
or-solve (just n) a = n
or-solve nothing  a = tuples a

-- Each number is an argument of the next step, so that it is solved once.
from-ones  : (n₁ n₂ n₃ : Nat) → Block j → Block j → Block j → Numbers
from-first : (n₁ n₂ n₃ n₁₂ n₁₃ : Nat) → Block j → Block j → Block j → Numbers
from-pairs : (n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ : Nat) → Block j → Block j → Block j → Numbers
from-ones n₁ n₂ n₃ a b c = from-first n₁ n₂ n₃ (or-solve (pair-known n₁ n₂) (joint a b)) (or-solve (pair-known n₁ n₃) (joint a c)) a b c
from-first n₁ n₂ n₃ n₁₂ n₁₃ a b c = from-pairs n₁ n₂ n₃ n₁₂ n₁₃ (or-solve (last-known n₁ n₂ n₃ n₁₂ n₁₃) (joint b c)) a b c
from-pairs n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ a b c = numbers n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ (or-solve (triple-known n₁ n₂ n₃ n₁₂ n₁₃ n₂₃) (triple a b c))

nested : Block j → Block j → Block j → Numbers
nested a b c = from-ones (tuples a) (tuples b) (tuples c) a b c

in-any-nested : Block j → Block j → Block j → Nat
in-any-nested a b c = any-of (nested a b c)

-- How many of the seven are solved
cost : Known → Nat
cost (just _) = 0
cost nothing  = 1

solves : Numbers → Nat
solves (numbers n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ _) =
  3 + ((cost (pair-known n₁ n₂) + cost (pair-known n₁ n₃)) + cost (last-known n₁ n₂ n₃ n₁₂ n₁₃)) + cost (triple-known n₁ n₂ n₃ n₁₂ n₁₃ n₂₃)

------------------------------------------------------------------------
-- Only the triple is wanted, and no smaller number is there. To look for containment first,
-- the first block and its two pairs are solved.
triple-by-pairs : Block j → Block j → Block j → Nat
triple-by-pairs a b c = go (tuples a) (tuples (joint a b))
  where
  go : Nat → Nat → Nat
  go n₁ n₁₂ = or-solve (if-same n₁₂ and 0 then 0 else nothing) (choice (n₁₂ == n₁))
    where
    choice : Bool → Block _
    choice true  = joint a c
    choice false = triple a b c
