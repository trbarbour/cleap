{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29D, the part that runs: limits for the number of different tuples that a family of
-- blocks shows, from the single blocks and from pairs only. Each block after the first ones
-- may name one earlier block as its parent. These edges form a forest. The numbers of the
-- blocks without those of the edges are an upper limit, and without those of all pairs a lower
-- one. Nothing larger than a pair is solved, and no proof is here.
module CA29D.Forest where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)

-- The members in order, the newest last. A name for one of them counts from the newest.
Family : Set → Nat → Set
Family X zero    = ⊤
Family X (suc n) = Family X n × X

at : {X : Set} {n : Nat} → Family X n → Var n → X
at {n = suc n} (xs , x) (inl _) = x
at {n = suc n} (xs , x) (inr i) = at xs i

-- Each member stands alone or below an earlier one.
Forest : Nat → Set
Forest zero    = ⊤
Forest (suc n) = Forest n × Maybe (Var n)

module Sums {X : Set} (meet : X → X → X) (number : X → Nat) where

  singles : {n : Nat} → Family X n → Nat
  singles {zero}  _        = 0
  singles {suc n} (xs , x) = singles xs + number x

  -- What the member has in common with its parent, and with each earlier member
  with-parent : {n : Nat} → Maybe (Var n) → Family X n → X → Nat
  with-parent nothing  xs x = 0
  with-parent (just i) xs x = number (meet (at xs i) x)

  with-each : {n : Nat} → Family X n → X → Nat
  with-each {zero}  _        x = 0
  with-each {suc n} (xs , y) x = with-each xs x + number (meet y x)

  edges : {n : Nat} → Forest n → Family X n → Nat
  edges {zero}  _       _        = 0
  edges {suc n} (F , o) (xs , x) = edges F xs + with-parent o xs x

  pairs : {n : Nat} → Family X n → Nat
  pairs {zero}  _        = 0
  pairs {suc n} (xs , x) = pairs xs + with-each xs x

  at-most : {n : Nat} → Forest n → Family X n → Nat
  at-most F xs = singles xs - edges F xs

  at-least : {n : Nat} → Family X n → Nat
  at-least xs = singles xs - pairs xs

  -- The exact number, to compare with: it solves every choice of members, 2^n - 1 of them.
  met-with : {n : Nat} → Family X n → X → Family X n
  met-with {zero}  _        x = tt
  met-with {suc n} (xs , y) x = met-with xs x , meet y x

  exactly : {n : Nat} → Family X n → Nat
  exactly {zero}  _        = 0
  exactly {suc n} (xs , x) = (exactly xs + number x) - exactly (met-with xs x)

-- For blocks: the numbers are CA27F's, and what two blocks have in common is their joint block.
module Blocks {j : Nat} = Sums {Block j} joint tuples
