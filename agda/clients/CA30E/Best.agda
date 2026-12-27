{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, what computes, third part: the upper limit for the union of many members, from
-- a forest that is chosen here. The single members are numbered first. The smaller of two
-- numbers is the first estimate of what the two have in common, and a pair is solved only
-- when no other edge could be heavier.
module CA30E.Best where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow
open import CA30E.Plan

module Choice {X : Set} (meet : X → X → X) (number : X → Nat) where

  shared : {n : Nat} → Family X n → Var n → Var n → Nat
  shared xs a b = number (meet (at xs a) (at xs b))

  at-most-both : {n : Nat} → Family Nat n → Var n → Var n → Nat
  at-most-both ns a b = smaller (at ns a) (at ns b)

  -- `allowed` pairs may be solved.
  chosen : {n : Nat} → Nat → Family Nat n → Family X n → Grown 0 n n
  chosen {n} allowed ns xs = start (shared xs) allowed (between (at-most-both ns) (named n))

  limit : {n : Nat} → Nat → Family X n → Nat
  limit {n} allowed xs = from (each number xs)
    where
    from : Family Nat n → Nat
    from ns = parts ns - parts (weights (chosen allowed ns xs))

-- The number of pairs
all-pairs : Nat → Nat
all-pairs zero    = 0
all-pairs (suc n) = all-pairs n + n

module Blocks {j : Nat} = Choice {Block j} joint tuples
