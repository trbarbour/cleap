{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13B, closed runs with results written by hand, and four machines that keep a
-- wrong thing at a pause or at a release.
module CA13B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Controls using (siblings)
open import CA10E.Controls using (again)
open import CA11C.Compressed using (Trie; leaf; node; at; put)
open import CA11C.Workloads using (after)
open import CA11F.Controls using (sevens; cut-early; barren)
open import CA11F.Machine using (paused; finished)
open import CA13B.Machine
open import CA13B.Simulation

root : {A : Set} → Nat → Tree A → State A
root n x = start n leaf x

------------------------------------------------------------------------
-- Quotas of zero and one, and releases

nothing-yet : (resume 0 (root 1 sevens) ≡ root 1 sevens) × (phase (root 1 sevens) ≡ paused)
nothing-yet = refl , refl

-- Two equal answers, released one at a time. A quota of zero releases nothing.
one-by-one : fst (session (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) (root 1 sevens))
           ≡ saw [] paused 1 ∷ saw [] paused 2 ∷ saw (7 ∷ []) paused 1 ∷ saw [] paused 1 ∷ saw (7 ∷ []) (finished exhausted) 0 ∷ saw [] (finished exhausted) 0 ∷ []
one-by-one = refl

-- A cut before the pause. The answer after it is still to come, and the cut stays.
cut-first : (seen (resume 2 (root 1 cut-early)) ≡ cut)
          × (fst (session (2 ∷ 5 ∷ []) (root 1 cut-early)) ≡ saw [] paused 1 ∷ saw (2 ∷ []) (finished cut) 0 ∷ [])
cut-first = refl , refl

no-answers : fst (session (4 ∷ 1 ∷ []) (root 2 barren)) ≡ saw [] paused 1 ∷ saw [] (finished exhausted) 0 ∷ []
no-answers = refl

------------------------------------------------------------------------
-- The same choice read again, on each side as it was decided there, and across pauses

read-again : (reports (finish (resume 1 (root 1 again))) ≡ outcome (0 ∷ 3 ∷ []) exhausted)
           × (reports (slices 9 1 (root 1 again)) ≡ outcome (0 ∷ 3 ∷ []) exhausted)
read-again = refl , refl

-- One choice below both sides of another. The pause comes when the left has decided it
-- both ways: the right has it open.
opposed : (fst (session (5 ∷ 9 ∷ []) (root 2 siblings)) ≡ saw (0 ∷ 1 ∷ []) paused 2 ∷ saw (2 ∷ 3 ∷ []) (finished exhausted) 0 ∷ [])
opposed = refl

------------------------------------------------------------------------
-- A split inside a long common prefix, on one side of a pause

far0 far1 : ID
far0 = after 20 (false ∷ [])
far1 = after 20 (true ∷ [])

parting : Tree Nat
parting = choice far0 (choice far1 (ret 0) (ret 1)) (choice far1 (ret 2) (ret 3))

single : ID → Bool → Trie Bool
single i b = node i (just b) leaf leaf

-- The first choice makes one node with 21 bits on each side.
unsplit : frontier (resume 1 (root 2 parting)) ≡ item 1 (single far0 false) (choice far1 (ret 0) (ret 1)) ∷ item 1 (single far0 true) (choice far1 (ret 2) (ret 3)) ∷ []
unsplit = refl

-- The left's next decision splits its label after 20 bits. What waits on the right still has its own.
split : frontier (resume 2 (root 2 parting)) ≡
          item 0 (node (after 20 []) nothing (single [] false) (single [] false)) (ret 0)
        ∷ item 0 (node (after 20 []) nothing (single [] false) (single [] true)) (ret 1)
        ∷ item 1 (single far0 true) (choice far1 (ret 2) (ret 3)) ∷ []
split = refl

split-done : reports (finish (resume 2 (root 2 parting))) ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
split-done = refl

------------------------------------------------------------------------
-- Fault 1: one store for the whole frontier, as a table that is updated in place. An
-- item has only the key to be set when its turn comes.

record Waiting (A : Set) : Set where
  constructor wait
  field
    fuel    : Nat
    key     : Maybe ID
    subtree : Tree A

module Shared {A : Set} where
  arrive : Maybe ID → Trie Bool → Trie Bool
  arrive nothing  t = t
  arrive (just i) t = put i true t

  go  : Nat → List A → Status → Trie Bool → List (Waiting A) → Outcome A
  goC : Maybe Bool → Nat → List A → Status → Nat → Trie Bool → ID → Tree A → Tree A → List (Waiting A) → Outcome A
  go zero    vs s t _                          = outcome vs s
  go (suc q) vs s t []                         = outcome vs s
  go (suc q) vs s t (wait n i (ret v) ∷ k)        = go q (vs ++ (v ∷ [])) s (arrive i t) k
  go (suc q) vs s t (wait n i (choice j l r) ∷ k) = goC (at (arrive i t) j) q vs s n (arrive i t) j l r k
  go (suc q) vs s t (wait n i fail ∷ k)           = go q vs s (arrive i t) k
  goC (just false) q vs s n       t j l r k = go q vs s t (wait n nothing l ∷ k)
  goC (just true)  q vs s n       t j l r k = go q vs s t (wait n nothing r ∷ k)
  goC nothing      q vs s zero    t j l r k = go q vs cut t k
  goC nothing      q vs s (suc n) t j l r k = go q vs s (put j false t) (wait n nothing l ∷ wait n (just j) r ∷ k)

shared : {A : Set} → Nat → Tree A → Outcome A
shared n x = Shared.go 1000 [] exhausted leaf (wait n nothing x ∷ [])

-- The key of the item itself is set right. What the left decided below it leaks: 2 is
-- lost, and the run says that it is done.
shared-loses : (shared 2 siblings ≡ outcome (0 ∷ 1 ∷ 3 ∷ []) exhausted) × (shared 2 parting ≡ outcome (0 ∷ 1 ∷ 3 ∷ []) exhausted)
shared-loses = refl , refl

-- Without a choice that comes again below both sides, nothing shows.
shared-unseen : (shared 1 again ≡ search 1 [] again) × (shared 2 cut-early ≡ search 2 [] cut-early)
shared-unseen = refl , refl

------------------------------------------------------------------------
-- Faults at a pause

each-item : {A : Set} → (Item A → Item A) → State A → State A
each-item {A} f (state vs s k) = state vs s (go k)
  where
  go : List (Item A) → List (Item A)
  go []      = []
  go (i ∷ k) = f i ∷ go k

-- 2. The stores are dropped to save room.
forget : {A : Set} → State A → State A
forget = each-item λ i → item (fuel i) leaf (subtree i)

forgotten : reports (finish (forget (resume 3 (root 2 again)))) ≡ outcome (0 ∷ 2 ∷ 3 ∷ []) exhausted
forgotten = refl

-- 3. All pending items are given the store of the first.
first-store : {A : Set} → State A → State A
first-store (state vs s [])      = state vs s []
first-store (state vs s (i ∷ k)) = each-item (λ j → item (fuel j) (store i) (subtree j)) (state vs s (i ∷ k))

crossed : reports (finish (first-store (resume 1 (root 1 again)))) ≡ outcome (0 ∷ 2 ∷ []) exhausted
crossed = refl

-- 4. A release that leaves the answers where they are.
copy-out : {A : Set} → State A → List A × State A
copy-out σ = so-far σ , σ

given-twice : fst (copy-out (resume 2 (root 1 sevens))) ++ answers (reports (finish (snd (copy-out (resume 2 (root 1 sevens)))))) ≡ 7 ∷ 7 ∷ 7 ∷ []
given-twice = refl
