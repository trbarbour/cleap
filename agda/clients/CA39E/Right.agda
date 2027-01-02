{-# OPTIONS --safe --cubical-compatible #-}

module CA39E.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13H.Language using (Val ; Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA36D.Regions using (as-family)
open import CA37R.Parts using (blocks-of)
open import CA37G.OfBlocks using (shows?)
open import CA38G.OfBlocks using (shown-by)
open import CA38H.View
open import CA38H.ViewRight using (module Right ; equal-is)
open import CA38H.FromLedger using (shown-at)
open import CA39E.Local

found-in : (i : Nat) (ks : List Nat) → found i ks ≡ true → i ∈ ks
found-in i [] ()
found-in i (k ∷ ks) h with equal i k in e
... | true = inl (sym (equal-is i k e))
... | false = inr (found-in i ks h)

module Proof {j n m : Nat} (as : Family (Block j) n) (g : Family (Var n) m)
             (V : View n) (ok : Right.True (shown-by as) V) where
  open Restrict g V
  here = each (at as) g
  module L = Right (shown-by here)
  module G = Right (shown-by as)

  selected : {k : Nat} (xs : Family (Var n) k) (i : Var k) → at (each (at as) xs) i ≡ at as (at xs i)
  selected {suc k} (xs , a) (inl _) = refl
  selected {suc k} (xs , a) (inr i) = selected xs i

  move : (i : Var m) (v : Val j) → shown-by here (place-of i) v ≡ true → shown-by as (origin i) v ≡ true
  move i v h = trans (shown-at as (at g i) v)
    (trans (cong (λ b → shows? b v) (sym (selected g i))) (trans (sym (shown-at here i v)) h))

  thirds : (a b : Var m) (ks : List Nat) (xs : List (Var m)) (W : View m) →
           ((i : Nat) → i ∈ ks → G.None₃ i (origin a) (origin b)) →
           L.True W → L.True (triples a b ks xs W)
  thirds a b [] xs W z h = h
  thirds a b (k ∷ ks) [] W z h = h
  thirds a b (k ∷ ks) (x ∷ xs) W z h with found (origin x) (k ∷ ks) in e
  ... | false = thirds a b (k ∷ ks) xs W z h
  ... | true = L.add-true (three (place-of x) (place-of a) (place-of b)) (triples a b (k ∷ ks) xs W)
      (λ v p q r → z (origin x) (found-in (origin x) (k ∷ ks) e) v (move x v p) (move a v q) (move b v r))
      (thirds a b (k ∷ ks) xs W z h)

  cell : (a b : Var m) (c : Maybe Nothing) (W : View m) →
         cell-at V (origin a) (origin b) ≡ c → L.True W → L.True (insert a b c W)
  cell a b nothing W e h = h
  cell a b (just (nothing-in true ks)) W e h = L.add-true (two (place-of a) (place-of b)) W
    (λ v p q → fst (G.each-cell ok (origin a) (origin b) _ e) refl v (move a v p) (move b v q)) h
  cell a b (just (nothing-in false ks)) W e h =
    thirds a b ks (slots m) W (snd (G.each-cell ok (origin a) (origin b) _ e)) h

  row-ok : (a : Var m) (xs : List (Var m)) (W : View m) → L.True W → L.True (row a xs W)
  row-ok a [] W h = h
  row-ok a (b ∷ bs) W h = cell a b _ (row a bs W) refl (row-ok a bs W h)

  rows-ok : (xs : List (Var m)) → L.True (rows xs)
  rows-ok [] = L.blank-true
  rows-ok (a ∷ xs) = row-ok a xs (rows xs) (rows-ok xs)

-- No order, coverage or uniqueness assumption on a regional list.
restricted : {j n : Nat} (as : Family (Block j) n) (xs : List (Var n)) (V : View n) →
             Right.True (shown-by as) V →
             Right.True (shown-by (blocks-of as xs)) (Restrict.local-view (as-family xs) V)
restricted as xs V h = Proof.rows-ok as (as-family xs) V h (slots _)

open import CA27F.Exact using (Lists)
open import CA29D.OfBlocks using (Some)
import CA38H.OfBlocks as Counter

-- Instantiate the actual counter theorem. Each skipped meeting, even
-- inside a nested job, has exactly the continuation of a paid empty solve.
module In-region {j n : Nat} (as : Family (Block j) n) (xs : List (Var n)) (V : View n)
                 (h : Right.True (shown-by as) V)
                 (us : List (Val j)) (U : Lists (Some (blocks-of as xs)) us) where
  skip-is-empty = Counter.known-step (blocks-of as xs) us U
    (Restrict.local-view (as-family xs) V) (restricted as xs V h)
