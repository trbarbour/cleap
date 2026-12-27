{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30D, the part that runs: a larger lower limit for the number of different tuples that
-- a family of blocks shows. CA29D's takes off every pair. A tuple of three or more blocks is then
-- taken off too often. Here some triples are added again: each member takes a forest over the
-- members before it, and each edge of that forest gives one triple, of its two ends and the
-- member. Nothing larger than a triple is solved, and no proof is here.
module CA30D.Triples where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at ; Forest ; module Sums)

-- For each member, a forest over the earlier ones
Plan : Nat → Set
Plan zero    = ⊤
Plan (suc n) = Plan n × Forest n

-- One forest is enough for all: each member takes the part before it.
prefixes : {n : Nat} → Forest n → Plan n
prefixes {zero}  _       = tt
prefixes {suc n} (F , _) = prefixes F , F

module Corrected {X : Set} (meet : X → X → X) (number : X → Nat) where
  open Sums meet number

  -- What a member and its parent have in common with a third one
  with-edge : {n : Nat} → Maybe (Var n) → Family X n → X → X → Nat
  with-edge nothing  xs y x = 0
  with-edge (just i) xs y x = number (meet (meet (at xs i) y) x)

  over : {n : Nat} → Forest n → Family X n → X → Nat
  over {zero}  _       _        x = 0
  over {suc n} (F , o) (xs , y) x = over F xs x + with-edge o xs y x

  triples : {n : Nat} → Plan n → Family X n → Nat
  triples {zero}  _       _        = 0
  triples {suc n} (P , G) (xs , x) = triples P xs + over G xs x

  corrected : {n : Nat} → Plan n → Family X n → Nat
  corrected P xs = (singles xs + triples P xs) - pairs xs

module Blocks {j : Nat} = Corrected {Block j} joint tuples
