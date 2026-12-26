{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22K, closed cases with results written by hand, and wrong ways to share.
module CA22K.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; made ; traced)
open import CA20L.Controls using (size ; wide)
open import CA20L.Priced
open import CA20L.Product using (pair ; pairs ; pair-traces ; Separate ; separate)
open import CA22K.Condition
open import CA22K.Overhead
open import CA22K.Tests

p k q far : ID
p   = true ∷ []
k   = false ∷ []
q   = false ∷ false ∷ []
far = true ∷ true ∷ true ∷ []

bit : ID → Tree Nat
bit i = choice i (ret 0) (ret 1)

-- Both trees ask for `k`, and each for a key of its own.
left-tree right-tree : Tree Nat
left-tree  = choice k (bit p) (choice p (ret 2) (ret 3))
right-tree = choice k (choice q (ret 5) (ret 6)) (ret 7)

------------------------------------------------------------------------
-- 1. The shared key is preset. CA20L's test refuses, and the product is right.

preset : Decisions
preset = (k , false) ∷ []

preset-tests : (separate left-tree right-tree ≡ false) × (settled preset left-tree right-tree ≡ true)
preset-tests = refl , refl
preset-pairs : pairs 9 preset left-tree right-tree ≡ outcome ((0 , 5) ∷ (0 , 6) ∷ (1 , 5) ∷ (1 , 6) ∷ []) exhausted
preset-pairs = refl
-- One unit for the first tree, and none is left.
preset-cut : (pairs 1 preset left-tree right-tree ≡ outcome [] cut) × (search 1 preset (pair left-tree right-tree) ≡ outcome [] cut)
preset-cut = refl , refl
preset-traces : pair-traces 5 preset left-tree right-tree
              ≡ outcome (trace (0 , 5) ((q , false) ∷ (p , false) ∷ []) 3 ∷ trace (0 , 6) ((q , true) ∷ (p , false) ∷ []) 3
                       ∷ trace (1 , 5) ((q , false) ∷ (p , true) ∷ []) 3 ∷ trace (1 , 6) ((q , true) ∷ (p , true) ∷ []) 3 ∷ []) exhausted
preset-traces = refl

------------------------------------------------------------------------
-- 2. The same key, open. Both tests say no, and both ways fall back.

open-tests : (settled [] left-tree right-tree ≡ false) × (clear ((p , false) ∷ (k , false) ∷ []) (keys right-tree) ≡ false)
open-tests = refl , refl
open-right : outcome ((0 , 5) ∷ (0 , 6) ∷ (1 , 5) ∷ (1 , 6) ∷ (2 , 7) ∷ (3 , 7) ∷ []) exhausted ≡ checked-pairs 9 [] left-tree right-tree
open-right = refl
open-guarded : guarded-pairs 9 [] left-tree right-tree ≡ checked-pairs 9 [] left-tree right-tree
open-guarded = refl
-- Unchecked, the product makes up pairs: `k` would be false on the left and true on the right.
open-wrong : size (answers (pairs 9 [] left-tree right-tree)) ≡ 12
open-wrong = refl
AnyOverlap : Set
AnyOverlap = (t u : Tree Nat) (n : Nat) (δ : Decisions) → pairs n δ t u ≡ search n δ (pair t u)
decided-first : AnyOverlap → ⊥
decided-first h with cong (λ o → size (answers o)) (h left-tree right-tree 9 [])
... | ()

------------------------------------------------------------------------
-- 3. A branch that conflicts and never succeeds. `k` is open and in both trees, but no success
-- has decided it. The test before the search is too careful. The one at a success isn't.

fails-on-k : Tree Nat
fails-on-k = choice p (ret 1) (choice k fail fail)

conflict-tests : (settled [] fails-on-k right-tree ≡ false) × (clear ((p , false) ∷ []) (keys right-tree) ≡ true)
conflict-tests = refl , refl
not-settled : Settled [] fails-on-k right-tree → ⊥
not-settled s = s k (inr (inr (inl refl))) (inl refl) refl
harmless : Harmless 9 [] fails-on-k right-tree
harmless = (refl , refl , tt) , tt
conflict-right : (pairs 9 [] fails-on-k right-tree ≡ outcome ((1 , 5) ∷ (1 , 6) ∷ (1 , 7) ∷ []) exhausted)
               × (search 9 [] (pair fails-on-k right-tree) ≡ outcome ((1 , 5) ∷ (1 , 6) ∷ (1 , 7) ∷ []) exhausted)
conflict-right = refl , refl
-- The failed way still has its price: with one unit it cuts, though the pair of ones is there.
failure-price : (guarded-pairs 1 [] (choice p (ret 1) (choice q fail fail)) (ret 4) ≡ outcome ((1 , 4) ∷ []) cut)
              × (guarded-pairs 2 [] (choice p (ret 1) (choice q fail fail)) (ret 4) ≡ outcome ((1 , 4) ∷ []) exhausted)
failure-price = refl , refl

-- Even the condition on successes isn't necessary for the pairs with plenty of fuel. Here the
-- first tree decides `k` as the only success of the second one has it. But the record has the
-- price of `k`, which this caller has paid, so with less fuel the product is cut too early.
careful-first careful-second : Tree Nat
careful-first  = choice k (ret 1) fail
careful-second = choice k (ret 8) fail
not-needed : (Harmless 9 [] careful-first careful-second → ⊥) × (pairs 9 [] careful-first careful-second ≡ search 9 [] (pair careful-first careful-second))
not-needed = (λ { ((() , _) , _) }) , refl
paid-twice : (pairs 1 [] careful-first careful-second ≡ outcome [] cut) × (search 1 [] (pair careful-first careful-second) ≡ outcome ((1 , 8) ∷ []) exhausted)
paid-twice = refl , refl

------------------------------------------------------------------------
-- 4. A decision of the caller that neither tree asks for changes nothing but the comparisons.

unrelated : Decisions
unrelated = (far , true) ∷ []
unrelated-right : (settled unrelated (bit p) (bit q) ≡ true) × (settled unrelated left-tree right-tree ≡ false)
                × (pairs 9 unrelated (bit p) (bit q) ≡ outcome ((0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ []) exhausted)
unrelated-right = refl , refl , refl

comparisons : (before [] (keys (bit p)) (keys (bit q)) ≡ 1) × (before unrelated (keys (bit p)) (keys (bit q)) ≡ 2)
            × (before preset (keys left-tree) (keys right-tree) ≡ 7) × (before [] (keys left-tree) (keys right-tree) ≡ 1)
            × (at-success ((p , false) ∷ []) (keys right-tree) ≡ 2)
comparisons = refl , refl , refl , refl , refl

-- Each key of the second tree is compared once at a success, however often the tree has it.
once : (size (keys (pair right-tree right-tree)) ≡ 8) × (size (distinct (pair right-tree right-tree)) ≡ 2)
once = refl , refl

------------------------------------------------------------------------
-- 5. Wrong tests

-- Wrong: a decided key is taken for a key that is decided as the first success decided it, so
-- overlap is allowed whenever SOME key is decided.
some-decided : Decisions → Tree Nat → Tree Nat → Nat → Outcome (Nat × Nat)
some-decided []      t u n = search n [] (pair t u)
some-decided (d ∷ δ) t u n = pairs n (d ∷ δ) t u
SomeIsEnough : Set
SomeIsEnough = (δ : Decisions) (t u : Tree Nat) (n : Nat) → some-decided δ t u n ≡ search n δ (pair t u)
all-of-them : SomeIsEnough → ⊥
all-of-them h with cong (λ o → size (answers o)) (h unrelated left-tree right-tree 9)
... | ()

-- Wrong: the record is made without the caller's decisions.
without-them : pairs 9 [] (bit p) right-tree ≡ outcome ((0 , 5) ∷ (0 , 6) ∷ (0 , 7) ∷ (1 , 5) ∷ (1 , 6) ∷ (1 , 7) ∷ []) exhausted
without-them = refl
with-them : pairs 9 preset (bit p) right-tree ≡ outcome ((0 , 5) ∷ (0 , 6) ∷ (1 , 5) ∷ (1 , 6) ∷ []) exhausted
with-them = refl

-- 6. A second tree that depends on the first VALUE isn't one tree. No keys are in common here,
-- and one record, made for the first value, is still wrong.
after : Nat → Tree Nat
after zero    = bit q
after (suc n) = ret 9
FixedTree : Set
FixedTree = (t : Tree Nat) (g : Nat → Tree Nat) (n : Nat) → Separate t (g 0) → pairs n [] t (g 0) ≡ search n [] (t >>=ᵀ λ a → g a >>=ᵀ λ b → ret (a , b))
value-matters : FixedTree → ⊥
value-matters h with cong (λ o → size (answers o)) (h (bit p) after 9 apart)
  where
  apart : Separate (bit p) (after 0)
  apart i (inl refl) (inl ())
  apart i (inl refl) (inr (inl ()))
  apart i (inl refl) (inr (inr ()))
  apart i (inr (inl ())) o
  apart i (inr (inr ())) o
... | ()

-- 7. The guard isn't asked if there is no success. The second tree has 2^200 ways.
no-success : guarded-pairs 9 [] (choice p fail fail) (wide 200 []) ≡ outcome {Nat × Nat} [] exhausted
no-success = refl

-- 8. The tests go no further than the limit. The part of 2^200 ways that two units reach has three splits and four more.
short-reach : (size (keys (trimmed 2 [] (wide 200 []))) ≡ 7) × (checked-pairs 2 [] (bit p) (wide 200 []) ≡ outcome [] cut) × (guarded-pairs 2 [] (bit p) (wide 200 []) ≡ outcome [] cut)
short-reach = refl , refl , refl
