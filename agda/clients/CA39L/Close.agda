{-# OPTIONS --safe --cubical-compatible #-}

module CA39L.Close where

open import Kics.Base
open import Kics.Bag using (cong; sym; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (Means; tested; test-true)
open import CA13H.Language using (Var)
open import CA23F.Numbers using (≤-plus)
open import CA29D.Forest using (Family; at)
open import CA30E.Grow using (each; everyone)
open import CA30R.Ledger using (Ledger; Limits; lowest; highest)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known; ledger)
open import CA34H.Cliques using (names)
open import CA34K.Once using (Each)
open import CA36D.Regions using (as-family; regions; part)
open import CA37D.Own using (Single; distinct; part-of)
open import CA37D.Turns using (Region; Held; Policy; singles; number-closes)
open import CA37S.Queues using (all-queues; map-list; new-queue; its-limits; sum-of)
open import CA39L.Evidence
open import CA39L.Order using (Sym; regions-order)
open import CA39L.Project using (restrict-to)

private variable
  n : Nat

Met : Limits → Set
Met k = highest k ≤ lowest k

met : (k : Limits) → meets k ≡ true → Met k
met k e = subst (Means (highest k) (lowest k)) e (tested (highest k) (lowest k))

list-back : (g : Region n) → names (as-family g) ≡ g
list-back [] = refl
list-back (x ∷ xs) = cong (x ∷_) (list-back xs)

module _ (ns : Family Nat n) (t : Ledger n) (s : Sym t) (w : Exact ns t) where

  local : (g : Region n) → g ∈ regions t → Single g →
    Exact (each (at ns) (as-family g)) (part t (as-family g))
  local g u h = restrict-to t (as-family g) (distinct g h) ns
    (subst (Ready ns t) (sym (list-back g)) λ xs p c →
      restrict ns t w xs (regions-order t s (names (everyone _)) g u xs c p) c)

module _ (which : {m : Nat} → Choice m) (policy : Policy) (ns : Family Nat n)
         (t : Known n) (hs : List (Held n)) (s : Sym (ledger t)) (w : Exact ns (ledger t)) where
  private
    gs = regions (ledger t)
    make = new-queue which ns t hs

  observed : (g : Region n) → g ∈ gs → Single g → Met (its-limits (make g))
  observed g i h = let u , e = local ns (ledger t) s w g i h in
    met (its-limits (make g)) (number-closes which (each (at ns) (as-family g)) (part-of t (as-family g)) u e)

  sum-met : Met (sum-of (all-queues which ns t hs))
  sum-met = go gs (λ g i → i) (singles which policy ns t)
    where
    go : (rs : List (Region n)) → ((g : Region n) → g ∈ rs → g ∈ gs) → Each Single rs →
      Met (sum-of (map-list make rs))
    go [] u h = tt
    go (g ∷ rs) u (h , r) = ≤-plus (highest k) (lowest k) (highest l) (lowest l)
      (observed g (u g (inl refl)) h) (go rs (λ a i → u a (inr i)) r)
      where
      k = its-limits (make g)
      l = sum-of (map-list make rs)
