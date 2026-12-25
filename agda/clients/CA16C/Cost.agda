{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16C, what recording and testing cost, as counts of a model. A run asks its
-- own decisions once at each choice that it visits, and the incoming state at some of
-- them. So a test never asks the new state more than a new run would.
module CA16C.Cost where

open import Kics.Base
open import Kics.Bag using (subst; sym; cong)
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace; made)
open import CA16C.Footprint

private variable
  A : Set

size : List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

-- The choices that a run visits
visits   : Nat → Decisions → Decisions → Tree A → Nat
visits-h : Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Nat
visits-i : Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Nat
visits n Δ δ (ret _)        = 0
visits n Δ δ (choice i l r) = suc (visits-h (decided i Δ) n Δ δ i l r)
visits n Δ δ fail           = 0
visits-h (just false) n Δ δ i l r = visits n Δ δ l
visits-h (just true)  n Δ δ i l r = visits n Δ δ r
visits-h nothing      n Δ δ i l r = visits-i (decided i δ) n Δ δ i l r
visits-i (just false) n       Δ δ i l r = visits n Δ δ l
visits-i (just true)  n       Δ δ i l r = visits n Δ δ r
visits-i nothing      zero    Δ δ i l r = 0
visits-i nothing      (suc n) Δ δ i l r = visits n ((i , false) ∷ Δ) δ l + visits n ((i , true) ∷ Δ) δ r

private
  up : (m n : Nat) → m ≤ n → m ≤ suc n
  up zero    n       p = tt
  up (suc m) zero    ()
  up (suc m) (suc n) p = up m n p

  +-≤ : (m m′ n n′ : Nat) → m ≤ m′ → n ≤ n′ → m + n ≤ m′ + n′
  +-≤ zero    zero     n n′ p q = q
  +-≤ zero    (suc m′) n n′ p q = up n (m′ + n′) (+-≤ zero m′ n n′ tt q)
  +-≤ (suc m) (suc m′) n n′ p q = +-≤ m m′ n n′ p q

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

-- The test asks the new state at most once for each choice that the old run visited.
test≤visits : (n : Nat) (Δ δ : Decisions) (t : Tree A) → size (footprint (walk n Δ δ t)) ≤ visits n Δ δ t
test≤home   : (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → size (footprint (at-home h n Δ δ i l r)) ≤ suc (visits-h h n Δ δ i l r)
test≤in     : (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A) → size (footprint (incoming d n Δ δ i l r)) ≤ visits-i d n Δ δ i l r
test≤visits n Δ δ (ret _)        = tt
test≤visits n Δ δ (choice i l r) = test≤home (decided i Δ) n Δ δ i l r
test≤visits n Δ δ fail           = tt
test≤home (just false) n Δ δ i l r = up (size (footprint (walk n Δ δ l))) (visits n Δ δ l) (test≤visits n Δ δ l)
test≤home (just true)  n Δ δ i l r = up (size (footprint (walk n Δ δ r))) (visits n Δ δ r) (test≤visits n Δ δ r)
test≤home nothing      n Δ δ i l r = test≤in (decided i δ) n Δ δ i l r
test≤in (just false) n       Δ δ i l r = test≤visits n Δ δ l
test≤in (just true)  n       Δ δ i l r = test≤visits n Δ δ r
test≤in nothing      zero    Δ δ i l r = tt
test≤in nothing      (suc n) Δ δ i l r = subst (_≤ (visits n _ δ l + visits n _ δ r)) (sym (size-++ L R))
  (+-≤ (size L) (visits n _ δ l) (size R) (visits n _ δ r) (test≤visits n _ δ l) (test≤visits n _ δ r))
  where
  L = footprint (walk n ((i , false) ∷ Δ) δ l)
  R = footprint (walk n ((i , true) ∷ Δ) δ r)

-- And the shorter list never asks more.
once≤ : (xs : List Need) → size (once xs) ≤ size xs
once≤ []       = tt
once≤ (x ∷ xs) = go (listed x (once xs))
  where
  go : (b : Bool) → size (addB b x (once xs)) ≤ suc (size xs)
  go true  = up (size (once xs)) (size xs) (once≤ xs)
  go false = once≤ xs

------------------------------------------------------------------------
-- The other costs, for tables

-- Comparisons of two entries while the shorter list is made
scan  : Need → List Need → Nat
scanB : Bool → Need → List Need → Nat
scan x []       = 0
scan x (y ∷ xs) = suc (scanB (listed x (y ∷ [])) x xs)
scanB true  x xs = 0
scanB false x xs = scan x xs

shortening : List Need → Nat
shortening []       = 0
shortening (x ∷ xs) = scan x (once xs) + shortening xs

-- Decisions held by the traces that are kept, each trace's list counted by itself
held : List (Trace A) → Nat
held []       = 0
held (x ∷ xs) = size (made x) + held xs

record Costs : Set where
  constructor costs-of
  field
    tree-keys visited in-footprint after-once compared traces-kept decisions-held : Nat

costs : Nat → Decisions → Tree A → Costs
costs n δ t = shareᴸ (recorded n δ t) λ r →
  costs-of (size (keys t)) (visits n [] δ t) (size (footprint r)) (size (once (footprint r))) (shortening (footprint r))
           (size (answers (traces r))) (held (answers (traces r)))
