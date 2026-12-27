{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29E, the part that runs: CA28P's seven numbers for three blocks, without solving what
-- is known to be empty. A pair with an empty block is empty, and so is the triple if one of the
-- pairs is. Otherwise each joint block is solved as before. No proof is here.
module CA29E.Short where

open import Kics.Base
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Three using (Numbers ; numbers ; triple ; any-of)

private variable
  j : Nat

-- The first two arguments are the numbers of the two blocks.
pair : Nat → Nat → Block j → Block j → Nat
pair zero    _       a b = 0
pair (suc _) zero    a b = 0
pair (suc _) (suc _) a b = tuples (joint a b)

-- The first three are those of the pairs. If none is empty, the triple is solved.
common : Nat → Nat → Nat → Block j → Block j → Block j → Nat
common zero    _       _       a b c = 0
common (suc _) zero    _       a b c = 0
common (suc _) (suc _) zero    a b c = 0
common (suc _) (suc _) (suc _) a b c = tuples (triple a b c)

-- Each number is an argument of the next step, so that it is solved once.
from-ones  : (n₁ n₂ n₃ : Nat) → Block j → Block j → Block j → Numbers
from-pairs : (n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ : Nat) → Block j → Block j → Block j → Numbers
from-ones n₁ n₂ n₃ a b c = from-pairs n₁ n₂ n₃ (pair n₁ n₂ a b) (pair n₁ n₃ a c) (pair n₂ n₃ b c) a b c
from-pairs n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ a b c = numbers n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ (common n₁₂ n₁₃ n₂₃ a b c)

short : Block j → Block j → Block j → Numbers
short a b c = from-ones (tuples a) (tuples b) (tuples c) a b c

in-any-short : Block j → Block j → Block j → Nat
in-any-short a b c = any-of (short a b c)

-- How many of the seven are solved
solved-pair : Nat → Nat → Nat
solved-pair zero    _       = 0
solved-pair (suc _) zero    = 0
solved-pair (suc _) (suc _) = 1

solves : Numbers → Nat
solves (numbers n₁ n₂ n₃ n₁₂ n₁₃ n₂₃ _) = 3 + ((solved-pair n₁ n₂ + solved-pair n₁ n₃) + solved-pair n₂ n₃) + of-three n₁₂ n₁₃ n₂₃
  where
  of-three : Nat → Nat → Nat → Nat
  of-three zero    _ _ = 0
  of-three (suc _) p q = solved-pair p q
