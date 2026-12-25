{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16C, closed cases with results written by hand, and three tests of a state
-- that are too weak.
module CA16C.Controls where

open import Kics.Base
open import Kics.Bag using (cong; sym; trans)
open import Kics.Runtime
open import CA13I.Keys using (keys; Agree)
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.Reuse
open import CA16C.First
open import CA16C.Cost

a b : ID
a = []
b = false ∷ []

coin : Tree Nat
coin = choice a (ret 0) (ret 1)

different : 0 ≡ 1 → ⊥
different ()

count : {A : Set} → Outcome A → Nat
count o = size (answers o)

------------------------------------------------------------------------
-- 1. A decided branch: the arm that is skipped may differ

skip : Tree Nat
skip = choice a (ret 0) (choice b (ret 1) (ret 2))

old new : Decisions
old = (a , false) ∷ (b , false) ∷ []
new = (a , false) ∷ (b , true) ∷ []

skip-asks : footprint (recorded 1 old skip) ≡ (a , just false) ∷ []
skip-asks = refl
skip-fits : Matches (footprint (recorded 1 old skip)) new
skip-fits = refl , tt
skip-reused : search 1 new skip ≡ on-answers value (traces (recorded 1 old skip))
skip-reused = reuse-search 1 skip old new skip-fits

-- CA13I's test asks for `b` too, and refuses.
skip-refused : Agree (keys skip) old new → ⊥
skip-refused (_ , () , _)

------------------------------------------------------------------------
-- 2. An open root with no fuel: the miss must be kept

coin-asks : recorded 0 [] coin ≡ run-of (outcome [] cut) ((a , nothing) ∷ [])
coin-asks = refl

left-decided : Decisions
left-decided = (a , false) ∷ []

coin-elsewhere : traced 0 left-decided coin ≡ outcome (trace 0 [] 0 ∷ []) exhausted
coin-elsewhere = refl

-- A test that only keeps the keys that were decided accepts every state here.
hits-only : List Need → List Need
hits-only []                   = []
hits-only ((i , nothing) ∷ xs) = hits-only xs
hits-only ((i , just d) ∷ xs)  = (i , just d) ∷ hits-only xs

forgetting-misses : ((n : Nat) (t : Tree Nat) (δ ε : Decisions) → Matches (hits-only (footprint (recorded n δ t))) ε → traced n ε t ≡ traced n δ t) → ⊥
forgetting-misses h = different (sym (cong count (h 0 coin [] left-decided tt)))

------------------------------------------------------------------------
-- 3. A key met again, and an older entry that is shadowed

again : Tree Nat
again = choice a (choice a (ret 0) (ret 1)) (choice a (ret 2) (ret 3))

-- Open before: the second question is answered by the run itself.
again-open : recorded 1 [] again ≡ run-of (outcome (trace 0 ((a , false) ∷ []) 0 ∷ trace 3 ((a , true) ∷ []) 0 ∷ []) exhausted) ((a , nothing) ∷ [])
again-open = refl
-- Decided before: the state is asked twice, and `once` keeps one.
again-decided : (footprint (recorded 1 left-decided again) ≡ (a , just false) ∷ (a , just false) ∷ [])
              × (once (footprint (recorded 1 left-decided again)) ≡ (a , just false) ∷ [])
again-decided = refl , refl

shadowed : Decisions
shadowed = (b , true) ∷ (a , false) ∷ (a , true) ∷ []
shadowed-fits : (matches (footprint (recorded 1 left-decided again)) shadowed ≡ true) × (matches (footprint (recorded 1 left-decided again)) ((a , true) ∷ (a , false) ∷ []) ≡ false)
shadowed-fits = refl , refl

------------------------------------------------------------------------
-- 4. A branch without an answer makes demands too

failing : Tree Nat
failing = choice a (choice b fail fail) (ret 1)

failing-asks : recorded 1 [] failing ≡ run-of (outcome (trace 1 ((a , true) ∷ []) 0 ∷ []) cut) ((a , nothing) ∷ (b , nothing) ∷ [])
failing-asks = refl

-- With `b` decided the answers are the same, and the search is finished.
b-decided : Decisions
b-decided = (b , true) ∷ []
failing-elsewhere : traced 1 b-decided failing ≡ outcome (trace 1 ((a , true) ∷ []) 0 ∷ []) exhausted
failing-elsewhere = refl
failing-refused : matches (footprint (recorded 1 [] failing)) b-decided ≡ false
failing-refused = refl

------------------------------------------------------------------------
-- 5. Going on with a key that the run never asked for

reads-b : Nat → Tree Nat
reads-b v = choice b (ret v) (ret (10 + v))

b-left b-right : Decisions
b-left  = (b , false) ∷ []
b-right = (b , true) ∷ []

coin-fits : Matches (footprint (recorded 1 b-left coin)) b-right
coin-fits = refl , tt
goes-on-right : search 1 b-right (coin >>=ᵀ reads-b) ≡ replay b-right reads-b (traces (recorded 1 b-left coin))
goes-on-right = reuse-then 1 coin b-left b-right coin-fits reads-b
right-answers : replay b-right reads-b (traces (recorded 1 b-left coin)) ≡ outcome (10 ∷ 11 ∷ []) exhausted
right-answers = refl
-- From the state of the old run the answers are those of the old place.
stale-answers : replay b-left reads-b (traces (recorded 1 b-left coin)) ≡ outcome (0 ∷ 1 ∷ []) exhausted
stale-answers = refl

------------------------------------------------------------------------
-- 6. The footprint of the first answer

-- The run stops at 0, and never asks for `b`.
first-asks : peek 2 [] [] skip ≡ (just (trace 0 ((a , false) ∷ []) 1) , (a , nothing) ∷ [])
first-asks = refl
first-fits : Matches (snd (peek 2 [] [] skip)) b-left
first-fits = refl , tt
-- The first answer is the same there, and the whole result isn't.
first-kept : peek 2 [] b-left skip ≡ peek 2 [] [] skip
first-kept = same-peek 2 [] skip [] b-left first-fits
whole-results : (search 2 [] skip ≡ outcome (0 ∷ 1 ∷ 2 ∷ []) exhausted) × (search 2 b-left skip ≡ outcome (0 ∷ 1 ∷ []) exhausted)
whole-results = refl , refl

one-answer-is-not-all : ((n : Nat) (t : Tree Nat) (δ ε : Decisions) → Matches (snd (peek n [] δ t)) ε → traced n ε t ≡ traced n δ t) → ⊥
one-answer-is-not-all h = off (cong count (h 2 skip [] b-left first-fits))
  where
  off : 2 ≡ 3 → ⊥
  off ()

------------------------------------------------------------------------
-- 7. What stays fixed, and what the footprint doesn't do

-- The same footprint, from another tree or with other fuel, says nothing.
other-tree : (footprint (recorded 1 [] (choice a (ret 5) fail)) ≡ footprint (recorded 1 [] coin))
           × (traces (recorded 1 [] (choice a (ret 5) fail)) ≡ outcome (trace 5 ((a , false) ∷ []) 0 ∷ []) exhausted)
other-tree = refl , refl
other-fuel : footprint (recorded 0 [] coin) ≡ footprint (recorded 1 [] coin)
other-fuel = refl

-- It isn't the least: both sides are equal here, and a state with the other side is refused.
alike : Tree Nat
alike = choice a (ret 5) (ret 5)
not-least : (traced 1 ((a , true) ∷ []) alike ≡ traced 1 ((a , false) ∷ []) alike) × (matches (footprint (recorded 1 ((a , false) ∷ []) alike)) ((a , true) ∷ []) ≡ false)
not-least = refl , refl

------------------------------------------------------------------------
-- 8. Costs

key : Nat → ID
key zero    = []
key (suc n) = false ∷ key n

-- A complete tree with one key for each level
levels : Nat → Tree Nat
levels zero    = ret 7
levels (suc n) = choice (key (suc n)) (levels n) (levels n)

skipping : Nat → Tree Nat
skipping n = choice a (ret 0) (levels n)

-- In order: keys in the tree, choices visited, footprint, footprint without
-- repetition, comparisons for that, traces kept, decisions held in them.
favourable : (costs 8 left-decided (skipping 4) ≡ costs-of 16 1 1 1 0 1 0) × (costs 8 left-decided (skipping 7) ≡ costs-of 128 1 1 1 0 1 0)
favourable = refl , refl
unfavourable : (costs 8 [] (levels 4) ≡ costs-of 15 15 15 4 29 16 64) × (costs 8 [] (levels 7) ≡ costs-of 127 127 127 7 543 128 896)
unfavourable = refl , refl
at-home-again : costs 1 [] again ≡ costs-of 3 3 1 1 0 2 2
at-home-again = refl
