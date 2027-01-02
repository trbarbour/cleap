{-# OPTIONS --safe --cubical-compatible #-}

module CA39E.Local where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; at)
open import CA38H.View

private variable
  m n : Nat

older : List (Var m) → List (Var (suc m))
older [] = []
older (a ∷ xs) = inr a ∷ older xs

slots : (m : Nat) → List (Var m)
slots zero = []
slots (suc m) = inl tt ∷ older (slots m)

found : Nat → List Nat → Bool
found i [] = false
found i (k ∷ ks) with equal i k
... | true = true
... | false = found i ks

-- Each slot retains its original occurrence. In particular, equal images
-- at different positions do not license reusing evidence for one another.
module Restrict {m n : Nat} (g : Family (Var n) m) (V : View n) where
  origin : Var m → Nat
  origin a = place-of (at g a)

  triples : (a b : Var m) → List Nat → List (Var m) → View m → View m
  triples a b [] xs W = W
  triples a b (k ∷ ks) [] W = W
  triples a b (k ∷ ks) (x ∷ xs) W with found (origin x) (k ∷ ks)
  ... | true = add (three (place-of x) (place-of a) (place-of b)) (triples a b (k ∷ ks) xs W)
  ... | false = triples a b (k ∷ ks) xs W

  insert : Var m → Var m → Maybe Nothing → View m → View m
  insert a b nothing W = W
  insert a b (just (nothing-in true _)) W = add (two (place-of a) (place-of b)) W
  insert a b (just (nothing-in false ks)) W = triples a b ks (slots m) W

  row : Var m → List (Var m) → View m → View m
  row a [] W = W
  row a (b ∷ bs) W = insert a b (cell-at V (origin a) (origin b)) (row a bs W)

  rows : List (Var m) → View m
  rows [] = blank
  rows (a ∷ xs) = row a xs (rows xs)

  local-view : View m
  local-view = rows (slots m)
