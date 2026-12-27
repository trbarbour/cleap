{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27M, closed cases with results written by hand.
module CA27M.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Replay using (Trace ; trace)
open import CA27M.Account
open import CA27M.Live

a b c d y : ID
a = left []
b = right []
c = left (left [])
d = left (right [])
y = right (left [])

-- Only what happens to records
notes : {C : Set} → Stream (Event C) → List (Event ⊥)
notes (yield (found _) s)    = notes s
notes (yield (made k) s)     = made k ∷ notes s
notes (yield (given-up k) s) = given-up k ∷ notes s
notes (yield (released k) s) = released k ∷ notes s
notes (done _)               = []

pairs-in : {C : Set} → Stream (Event (Trace C)) → List C × Status
pairs-in s = go (only s)
  where
  go : {C : Set} → Stream (Trace C) → List C × Status
  go (yield x s) = Trace.value x ∷ fst (go s) , snd (go s)
  go (done p)    = [] , p

-- `c` is in both trees. The whole second tree has three answers, and two if `c` is `false`.
second : Tree Nat
second = choice c (choice y (ret 10) (ret 11)) (ret 12)

-- An answer before `c`, three below it, and one that comes back to the whole second tree
in-each-other : Tree Nat
in-each-other = choice a (choice b (ret 0) (choice c (choice d (ret 1) (ret 2)) (ret 3))) (ret 9)

all-eleven : List (Nat × Nat)
all-eleven = (0 , 10) ∷ (0 , 11) ∷ (0 , 12) ∷ (1 , 10) ∷ (1 , 11) ∷ (2 , 10) ∷ (2 , 11) ∷ (3 , 12) ∷ (9 , 10) ∷ (9 , 11) ∷ (9 , 12) ∷ []

of : Nat → Stream (Event (Trace (Nat × Nat)))
of allowance = events true allowance 9 [] in-each-other second

------------------------------------------------------------------------
-- Two records, of three entries and of two. Five places are enough for both.

both-fit : (notes (of 5) ≡ made 3 ∷ made 2 ∷ released 2 ∷ released 3 ∷ []) × (highest 0 (of 5) ≡ 5)
both-fit = refl , refl

-- WITH FOUR, EACH OF THEM WOULD FIT, AND NOT BOTH. The outer one has given out pairs already when
-- the inner one fills the one place that is left.
not-together : (notes (of 4) ≡ made 3 ∷ given-up 1 ∷ released 3 ∷ []) × (highest 0 (of 4) ≡ 4)
not-together = refl , refl

-- With two the outer one is given up, and later the inner one finds place.
only-inner : notes (of 2) ≡ given-up 2 ∷ made 2 ∷ released 2 ∷ []
only-inner = refl

none-at-all : (notes (of 0) ≡ given-up 0 ∷ given-up 0 ∷ []) × (highest 0 (of 0) ≡ 0)
none-at-all = refl , refl

-- The pairs are the same each time.
same-pairs : (pairs-in (of 5) ≡ (all-eleven , exhausted)) × (pairs-in (of 4) ≡ (all-eleven , exhausted)) × (pairs-in (of 2) ≡ (all-eleven , exhausted)) × (pairs-in (of 0) ≡ (all-eleven , exhausted))
same-pairs = refl , refl , refl , refl

-- The work of a record that is given up is counted.
charged : (all-made (of 5) ≡ 5) × (all-made (of 4) ≡ 4) × (all-made (of 2) ≡ 4)
charged = refl , refl , refl

------------------------------------------------------------------------
-- Nobody asks for the outer record again once the walk has gone right for good.

no-way-back : Tree Nat
no-way-back = choice a (ret 0) (choice c (choice d (ret 1) (ret 2)) (ret 3))

given-back-early : (notes (events true 9 9 [] no-way-back second) ≡ made 3 ∷ released 3 ∷ made 2 ∷ released 2 ∷ []) × (highest 0 (events true 9 9 [] no-way-back second) ≡ 3)
given-back-early = refl , refl

-- Without that rule the outer one stays, and the last answer has a record made for itself alone.
kept-till-the-end : (notes (events false 9 9 [] no-way-back second) ≡ made 3 ∷ made 2 ∷ released 2 ∷ made 1 ∷ released 1 ∷ released 3 ∷ []) × (highest 0 (events false 9 9 [] no-way-back second) ≡ 5)
kept-till-the-end = refl , refl

-- If every decision is on a key of the second tree, no record can serve twice, and none is made.
each-alone : notes (events true 9 9 [] (choice c (ret 0) (ret 1)) second) ≡ []
each-alone = refl

------------------------------------------------------------------------
-- A cut, and a decision of the caller

-- Two choices: only the last answer has one left, and that opens the answer 12 alone.
still-cut : pairs-in (events true 9 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , cut)
still-cut = refl

decided-before : pairs-in (events true 9 9 ((c , true) ∷ []) in-each-other second) ≡ ((0 , 12) ∷ (3 , 12) ∷ (9 , 12) ∷ [] , exhausted)
decided-before = refl
