{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, closed cases with results written by hand.
module CA29M.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (Trace)
open import CA27M.Controls using (a ; b ; c ; d ; y ; second ; in-each-other ; all-eleven ; no-way-back)
open import CA29M.Scoped
open import CA29M.Tally

-- Only what happens to the accounts
notes : {C : Set} → Stream (Event C) → List (Event ⊥)
notes (yield (found _) s)      = notes s
notes (yield (has-keys k) s)   = has-keys k ∷ notes s
notes (yield (no-keys k) s)    = no-keys k ∷ notes s
notes (yield (made k v) s)     = made k v ∷ notes s
notes (yield (no-place k v) s) = no-place k v ∷ notes s
notes (yield (no-work k v) s)  = no-work k v ∷ notes s
notes (yield (released k) s)   = released k ∷ notes s
notes (done _)                 = []

pairs-in : {C : Set} → Stream (Event (Trace C)) → List C × Status
pairs-in s = go (only s)
  where
  go : {C : Set} → Stream (Trace C) → List C × Status
  go (yield x s) = Trace.value x ∷ fst (go s) , snd (go s)
  go (done p)    = [] , p

-- CA27M's trees. The second one has five nodes and three answers. Below `c` on its left four nodes are
-- visited: `c` itself, `y` and two answers.
of : (places work : Nat) → Stream (Event (Trace (Nat × Nat)))
of l w = events true l w 9 [] in-each-other second

------------------------------------------------------------------------
-- Enough of both: five places, and work for 5 + 5 + 4 visits

both-enough : (notes (of 5 14) ≡ has-keys 5 ∷ made 3 5 ∷ made 2 4 ∷ released 2 ∷ released 3 ∷ []) × ((highest 0 (of 5 14) ≡ 5) × (spent (of 5 14) ≡ 14))
both-enough = refl , refl , refl

-- ONE PLACE SHORT. The outer record is a full parent. The inner one fills the last place, and its fourth
-- visit finds an answer without one. All four visits stay paid, and the place is given back.
one-place-short : (notes (of 4 14) ≡ has-keys 5 ∷ made 3 5 ∷ no-place 1 4 ∷ released 3 ∷ []) × ((highest 0 (of 4 14) ≡ 4) × (spent (of 4 14) ≡ 14))
one-place-short = refl , refl , refl

-- ONE VISIT SHORT. Every node but the last was visited, and its first answer had a place.
one-visit-short : (notes (of 5 13) ≡ has-keys 5 ∷ made 3 5 ∷ no-work 1 3 ∷ released 3 ∷ []) × ((highest 0 (of 5 13) ≡ 4) × (spent (of 5 13) ≡ 13))
one-visit-short = refl , refl , refl

-- With one of each short, the node is looked for first.
both-short : notes (of 4 13) ≡ has-keys 5 ∷ made 3 5 ∷ no-work 1 3 ∷ released 3 ∷ []
both-short = refl

-- A full parent: no place is free below it. The third visit finds an answer, and two don't come so far.
full-parent : (notes (of 3 14) ≡ has-keys 5 ∷ made 3 5 ∷ no-place 0 3 ∷ released 3 ∷ []) × (notes (of 3 12) ≡ has-keys 5 ∷ made 3 5 ∷ no-work 0 2 ∷ released 3 ∷ [])
full-parent = refl , refl

-- Places that were given back serve again. Work doesn't: the outer record has spent five visits, and the inner one needs four more.
places-come-back : (notes (of 2 13) ≡ has-keys 5 ∷ no-place 2 5 ∷ no-work 1 3 ∷ []) × (notes (of 2 14) ≡ has-keys 5 ∷ no-place 2 5 ∷ made 2 4 ∷ released 2 ∷ [])
places-come-back = refl , refl

-- Not even the keys. Then no record is begun, however many places there are.
no-keys-known : (notes (of 99 4) ≡ no-keys 4 ∷ []) × (notes (of 99 0) ≡ no-keys 0 ∷ [])
no-keys-known = refl , refl

-- The keys and nothing more: nothing else is tried.
only-keys : notes (of 99 5) ≡ has-keys 5 ∷ []
only-keys = refl

same-pairs : ((pairs-in (of 5 14) ≡ (all-eleven , exhausted)) × (pairs-in (of 4 14) ≡ (all-eleven , exhausted)))
           × ((pairs-in (of 5 13) ≡ (all-eleven , exhausted)) × ((pairs-in (of 2 14) ≡ (all-eleven , exhausted)) × (pairs-in (of 0 4) ≡ (all-eleven , exhausted))))
same-pairs = (refl , refl) , refl , refl , refl

------------------------------------------------------------------------
-- An empty record takes no place and costs seven visits.

empty : Tree Nat
empty = choice c (choice y fail fail) (choice y fail fail)

three : Tree Nat
three = choice a (ret 0) (choice b (ret 1) (ret 2))

free-of-places : (notes (events true 0 14 9 [] three empty) ≡ has-keys 7 ∷ made 0 7 ∷ released 0 ∷ []) × (spent (events true 0 14 9 [] three empty) ≡ 14)
free-of-places = refl , refl

not-of-work : (notes (events true 99 13 9 [] three empty) ≡ has-keys 7 ∷ no-work 0 6 ∷ []) × (pairs-in (events true 99 13 9 [] three empty) ≡ ([] , exhausted))
not-of-work = refl , refl

------------------------------------------------------------------------
-- An early release: the outer record's three places go back first, so three are enough.

given-back-early : (notes (events true 3 99 9 [] no-way-back second) ≡ has-keys 5 ∷ made 3 5 ∷ released 3 ∷ made 2 4 ∷ released 2 ∷ []) × (spent (events true 3 99 9 [] no-way-back second) ≡ 14)
given-back-early = refl , refl

kept-till-the-end : notes (events false 3 99 9 [] no-way-back second) ≡ has-keys 5 ∷ made 3 5 ∷ no-place 0 3 ∷ no-place 0 2 ∷ released 3 ∷ []
kept-till-the-end = refl

------------------------------------------------------------------------
-- Before the first pair the keys and one record are paid for.

before-the-first : (spent-first (of 5 14) ≡ 10) × (spent-first (of 2 14) ≡ 10)
before-the-first = refl , refl

-- A cut, and a decision of the caller, with too little of each
still-cut : (pairs-in (events true 9 99 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , cut)) × (pairs-in (events true 0 1 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , cut))
still-cut = refl , refl

decided-before : (pairs-in (events true 9 99 9 ((c , true) ∷ []) in-each-other second) ≡ ((0 , 12) ∷ (3 , 12) ∷ (9 , 12) ∷ [] , exhausted))
               × (pairs-in (events true 0 2 9 ((c , true) ∷ []) in-each-other second) ≡ ((0 , 12) ∷ (3 , 12) ∷ (9 , 12) ∷ [] , exhausted))
decided-before = refl , refl
