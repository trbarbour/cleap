{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, closed runs with results written by hand, three searches that keep a wrong
-- store, and how many cells an update makes.
module CA17D.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Controls using (siblings)
open import CA11C.Compressed
open import CA11E.Controls using (a; b; again; sevens; barren)
open import CA11C.Workloads using (after)
open import CA11F.Machine using (length)
open import CA12A.Controls using (c) renaming (deep to left-deep)
open import CA13B.Controls using (parting; far0; far1; single)
open import CA14G.Controls using (constant)
open import CA14G.Rounds using (keeping)
import CA14G.Demand as D
open import CA17D.Machine
open import CA17D.Same
open import CA17D.Client
open import CA17D.Size
open import CA17D.Workloads

-- From limit 0, in steps of one.
begin : Tree Nat → Search Nat
begin = opening 0 0

everything : List (Nat × Nat)
everything = (100 , 200) ∷ []

------------------------------------------------------------------------
-- Rounds, requests and quotas

-- An answer of price 3 on the left, one of price 1 on the right.
by-rounds : rounds left-deep 0 (0 ∷ 0 ∷ 0 ∷ []) ≡ outcome [] cut ∷ outcome (2 ∷ []) cut ∷ outcome [] cut ∷ outcome (1 ∷ []) exhausted ∷ []
by-rounds = refl

-- Two equal values, one answer at a time.
one-by-one : fst (requests constant ((1 , 100) ∷ (1 , 100) ∷ (1 , 100) ∷ (1 , 100) ∷ []) (begin sevens)) ≡ (7 ∷ []) ∷ (8 ∷ []) ∷ (7 ∷ []) ∷ [] ∷ []
one-by-one = refl

-- A quota of zero, before, between and after.
zero-quota : fst (requests constant ((1 , 0) ∷ (1 , 100) ∷ (1 , 0) ∷ (9 , 100) ∷ (9 , 0) ∷ []) (begin sevens)) ≡ [] ∷ (7 ∷ []) ∷ [] ∷ (8 ∷ 7 ∷ []) ∷ [] ∷ []
zero-quota = refl
stays-put : ask constant 5 0 (begin sevens) ≡ begin sevens
stays-put = refl

no-answers : (fst (requests constant everything (begin barren)) ≡ [] ∷ []) × Done (now′ (snd (requests constant everything (begin barren))))
no-answers = refl , tt , tt

------------------------------------------------------------------------
-- One decision that is already fixed

-- Before the search: the choice costs nothing, and only the side that was fixed is there.
fixed : (now (resume 1 (start 0 (single a true) again)) ≡ item 0 (single a true) (choice a (ret 2) (ret 3)) ∷ [])
      × (resume 3 (start 0 (single a true) again) ≡ state (3 ∷ []) [] [])
fixed = refl , refl

-- By the search: the store was made when the choice was opened, and is read after it.
read-again : (later (now′ (ticks constant 1 (begin again))) ≡ waits leaf a (choice a (ret 0) (ret 1)) (choice a (ret 2) (ret 3)) ∷ [])
           × (now (now′ (ticks constant 2 (begin again))) ≡ item 0 (single a false) (choice a (ret 0) (ret 1)) ∷ item 0 (single a true) (choice a (ret 2) (ret 3)) ∷ [])
           × (fst (requests constant everything (begin again)) ≡ (0 ∷ 3 ∷ []) ∷ [])
read-again = refl , refl , refl

------------------------------------------------------------------------
-- A key that comes again two rounds later, on both sides, after a key of its own

late : Tree Nat
late = choice a (choice b (choice a (ret 0) (ret 1)) fail) (choice c (choice b (choice a (ret 2) (ret 3)) (ret 4)) fail)

-- After the round with limit 1 both sides of `a` wait, each with its own decision.
both-wait : later (resume 9 (raise 0 (resume 9 (start 0 leaf late))))
          ≡ waits (single a true) c (choice b (choice a (ret 2) (ret 3)) (ret 4)) fail ∷ waits (single a false) b (choice a (ret 0) (ret 1)) fail ∷ []
both-wait = refl

late-answers : rounds late 0 (0 ∷ 0 ∷ 0 ∷ []) ≡ outcome [] cut ∷ outcome [] cut ∷ outcome (0 ∷ []) cut ∷ outcome (3 ∷ 4 ∷ []) exhausted ∷ []
late-answers = refl

-- An example of the measured family.
broom-answers : fst (requests constant ((3 , 60) ∷ (9 , 60) ∷ []) (begin (broom 1 (close 3)))) ≡ (0 ∷ 2 ∷ 4 ∷ []) ∷ (6 ∷ []) ∷ []
broom-answers = refl

------------------------------------------------------------------------
-- A split below a long common prefix. One side splits its label, and the other, which
-- waited beside it, still has its own

unsplit : later (resume 9 (raise 0 (resume 9 (start 0 leaf parting)))) ≡ waits (single far0 true) far1 (ret 2) (ret 3) ∷ waits (single far0 false) far1 (ret 0) (ret 1) ∷ []
unsplit = refl

split : now (raise 0 (resume 9 (raise 0 (resume 9 (start 0 leaf parting))))) ≡
          item 0 (node (after 20 []) nothing (single [] false) (single [] false)) (ret 0) ∷ item 0 (node (after 20 []) nothing (single [] false) (single [] true)) (ret 1)
        ∷ item 0 (node (after 20 []) nothing (single [] true) (single [] false)) (ret 2) ∷ item 0 (node (after 20 []) nothing (single [] true) (single [] true)) (ret 3) ∷ []
split = refl

------------------------------------------------------------------------
-- Wrong stores. Each fault changes what waits, between two rounds

each-waiting : (Trie Bool → Trie Bool) → State Nat → State Nat
each-waiting f (state vs k ws) = state vs k (go ws)
  where
  go : List (Waiting Nat) → List (Waiting Nat)
  go []                   = []
  go (waits t i l r ∷ ws) = waits (f t) i l r ∷ go ws

-- One round for each limit up to 3, with the fault before each raise.
with-fault : (State Nat → State Nat) → Tree Nat → List Nat
with-fault f x = fst (collect (go 3 (resume 100 (start 0 leaf x))))
  where
  go : Nat → State Nat → State Nat
  go zero    σ = σ
  go (suc m) σ = go m (resume 100 (raise 0 (f σ)))

unharmed : (with-fault (λ σ → σ) late ≡ 0 ∷ 3 ∷ 4 ∷ []) × (with-fault (λ σ → σ) siblings ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
unharmed = refl , refl

-- 1. One store for all that wait, as if they were one path: that of the last one put off.
one-store : State Nat → State Nat
one-store (state vs k [])                     = state vs k []
one-store (state vs k ws@(waits t _ _ _ ∷ _)) = each-waiting (λ _ → t) (state vs k ws)

-- The left side reads the decision of the right one: 1 instead of 0.
sibling-leaks : with-fault one-store late ≡ 1 ∷ 3 ∷ 4 ∷ []
sibling-leaks = refl
-- Where no key comes again, nothing shows.
leak-unseen : with-fault one-store siblings ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
leak-unseen = refl

-- 2. The stores are dropped while a choice waits. The old decision is made again both ways.
forgotten : with-fault (each-waiting λ _ → leaf) late ≡ 0 ∷ 1 ∷ 4 ∷ []
forgotten = refl

-- 3. A store that has the waiting choice already decided does no harm to the search:
-- opening it puts another decision in its place. But such an item isn't like the list's.
too-early : with-fault (each-waiting (put b false)) siblings ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
too-early = refl

------------------------------------------------------------------------
-- How many nodes an update makes; the rest of the old trie is shared. A list makes one
-- cell, whatever the keys.

made  : {V : Set} → ID → Trie V → Nat
madeM : {V : Set} → Meet → Trie V → Trie V → Nat
made i leaf           = 1
made i (node w m l r) = madeM (meet w i) l r
madeM same             l r = 1
madeM (beyond false j) l r = suc (made j l)
madeM (beyond true j)  l r = suc (made j r)
madeM (inside _ _)     l r = 2
madeM (apart _ _ _)    l r = 3

-- For the keys of a path, one after the other, all decided to the left.
copied : List ID → List Nat
copied = go leaf
  where
  go : Trie Bool → List ID → List Nat
  go t []       = []
  go t (i ∷ is) = made i t ∷ go (put i false t) is

copied-close : copied (close 12) ≡ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ 11 ∷ 12 ∷ []
copied-close = refl
copied-wide : copied (wide 12) ≡ 1 ∷ 2 ∷ 2 ∷ 4 ∷ 5 ∷ 3 ∷ 4 ∷ 5 ∷ 5 ∷ 4 ∷ 5 ∷ 3 ∷ []
copied-wide = refl
copied-deep : copied (deep 50 12) ≡ 1 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ 11 ∷ 12 ∷ 13 ∷ []
copied-deep = refl

-- The counts of `Size.kept≤`, where the bound is far off: eight choices wait after five
-- decisions each. The lists have 40 bindings counted item by item, and the tries 40 nodes.
-- But the 40 bindings are 1 + 1 + 2 + 4 + 8 cells, since paths share what lies above
-- both; no node is shared, as the last decision of each path made all five (`copied-close`).
eight : State Nat
eight = resume 100 (raise 4 (resume 100 (start 0 leaf (broom 2 (close 6)))))

counted : (length (later eight) ≡ 8) × (waiting-nodes (later eight) ≡ 40)
counted = refl , refl
