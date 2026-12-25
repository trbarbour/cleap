{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, closed trees with results written by hand, and three searches that are
-- each wrong in one respect.
module CA14G.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA11E.Controls using (a; b; again; sevens; barren)
open import CA11F.Machine as F using (length)
open import CA11F.Work using (cost)
open import CA12A.Controls using (c; deep)
open import CA12A.Layers using (ranked)
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Rounds
open import CA14G.Counts
open import CA14G.Demand
open import CA14G.Workloads

constant double : Nat → Nat
constant g = g
double g = suc (g + g)

------------------------------------------------------------------------
-- An answer of price 3 on the left, one of price 1 on the right

-- Limits 0, 1, 2 and 3. The cheap one comes first, and each comes once.
by-rounds : keeping [] deep 0 (0 ∷ 0 ∷ 0 ∷ []) ≡ outcome [] cut ∷ outcome (2 ∷ []) cut ∷ outcome [] cut ∷ outcome (1 ∷ []) exhausted ∷ []
by-rounds = refl
again-by-rounds : repeating [] deep 0 (0 ∷ 0 ∷ 0 ∷ []) ≡ keeping [] deep 0 (0 ∷ 0 ∷ 0 ∷ [])
again-by-rounds = refl

-- Steps of one give CA12A's order. A first limit that is high enough gives the depth-first one.
one-round : keeping [] deep 3 [] ≡ search 3 [] deep ∷ []
one-round = refl
cheapest-first : answers (ranked 3 [] deep) ≡ 2 ∷ 1 ∷ []
cheapest-first = refl

-- Within a round the order is that of the tree: with limits 0 and 3 the dear answer is first.
in-one-band : keeping [] deep 0 (2 ∷ []) ≡ outcome [] cut ∷ outcome (1 ∷ 2 ∷ []) exhausted ∷ []
in-one-band = refl

------------------------------------------------------------------------
-- Equal values in two rounds, a key that is met again, and only failures

equal-values : keeping [] sevens 1 (0 ∷ []) ≡ outcome (7 ∷ []) cut ∷ outcome (8 ∷ 7 ∷ []) exhausted ∷ []
equal-values = refl

-- The decision is still there after the round in which it was made.
read-again : keeping [] again 0 (0 ∷ []) ≡ outcome [] cut ∷ outcome (0 ∷ 3 ∷ []) exhausted ∷ []
read-again = refl

no-answers : keeping [] barren 0 (0 ∷ 0 ∷ []) ≡ repeating [] barren 0 (0 ∷ 0 ∷ [])
no-answers = refl

-- A round after the end adds nothing.
after-the-end : keeping [] deep 3 (5 ∷ []) ≡ outcome (1 ∷ 2 ∷ []) exhausted ∷ outcome [] exhausted ∷ []
after-the-end = refl

-- While a round is going on, raising the limit does nothing.
not-yet : Keep.raise 4 (Keep.resume 1 (Keep.start 1 [] sevens)) ≡ Keep.resume 1 (Keep.start 1 [] sevens)
not-yet = refl

------------------------------------------------------------------------
-- A client asks for one answer, for one more, and for the rest

one-by-one : fst (requests constant ((1 , 100) ∷ (1 , 100) ∷ (1 , 100) ∷ (1 , 100) ∷ []) (opening 0 0 [] sevens)) ≡ (7 ∷ []) ∷ (8 ∷ []) ∷ (7 ∷ []) ∷ [] ∷ []
one-by-one = refl

-- A quota that is spent before there is an answer. The next request goes on.
too-little : fst (requests constant ((1 , 1) ∷ (0 , 100) ∷ (1 , 100) ∷ []) (opening 0 0 [] sevens)) ≡ [] ∷ [] ∷ (7 ∷ []) ∷ []
too-little = refl

------------------------------------------------------------------------
-- What a limit gains: an answer of price 2, beside trees of height 6 that only fail

held : Keep.Search Nat → List Nat
held s = Keep.latest (Keep.now′ s)

quick : (held (Keep.ask constant 1 8 (opening 0 0 [] (hidden 2 6 []))) ≡ []) × (held (Keep.ask constant 1 9 (opening 0 0 [] (hidden 2 6 []))) ≡ 0 ∷ [])
quick = refl , refl
-- Depth first, all of both trees comes before it.
slow : (F.latest (F.resume 256 (F.start 20 [] (hidden 2 6 []))) ≡ []) × (F.latest (F.resume 257 (F.start 20 [] (hidden 2 6 []))) ≡ 0 ∷ [])
slow = refl , refl

-- What it loses: where all answers are deep, depth first has the first one after 6
-- choices, and the other search has to finish all rounds below them.
deep-first : F.latest (F.resume 7 (F.start 20 [] (flood 6 []))) ≡ 1 ∷ []
deep-first = refl
deep-last : (held (Keep.ask constant 1 69 (opening 0 0 [] (flood 6 []))) ≡ []) × (held (Keep.ask constant 1 70 (opening 0 0 [] (flood 6 []))) ≡ 1 ∷ [])
deep-last = refl , refl

------------------------------------------------------------------------
-- What each costs. A chain of 16 choices, in steps of one and with limits that double

steps doublings : List Nat
steps     = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
doublings = 0 ∷ 1 ∷ 3 ∷ 7 ∷ []

chain full : Tree Nat
chain = hidden 16 0 []
full  = bushy 8 []

chain-kept : cost 0 [] chain + kept-work [] chain 0 steps ≡ 33
chain-kept = refl
chain-repeats : cost 0 [] chain + repeated-work [] chain 0 steps ≡ 289
chain-repeats = refl
chain-doubles : cost 1 [] chain + repeated-work [] chain 1 doublings ≡ 67
chain-doubles = refl

-- On a complete tree of height 8 the last round is about half of all.
full-kept : cost 0 [] full + kept-work [] full 0 (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) ≡ 511
full-kept = refl
full-repeats : cost 0 [] full + repeated-work [] full 0 (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) ≡ 1013
full-repeats = refl

-- There 2^n choices wait at limit n, and on the chain one does.
full-waits : length (defer 7 [] full) ≡ power 7
full-waits = refl
chain-waits : length (defer 7 [] chain) ≡ 1
chain-waits = refl

------------------------------------------------------------------------
-- Three wrong searches. Each keeps or repeats too much or too little.

-- What waits is taken up again without the decision that was open there.
undecided : Nat → List (Waiting Nat) → List (Item Nat)
undecided g []                   = []
undecided g (waits δ i l r ∷ ws) = item g δ l ∷ item g δ r ∷ undecided g ws

undecided-invents : (found (undecided 1 (defer 0 [] again)) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []) × (band 0 1 [] again ≡ 0 ∷ 3 ∷ [])
undecided-invents = refl , refl

-- Begins again without the silence up to the old limit: that is a new search.
loud : (answers (search 1 [] sevens) ++ answers (search 2 [] sevens) ≡ 7 ∷ 7 ∷ 8 ∷ 7 ∷ []) × (answers (search 1 [] sevens) ++ band 1 0 [] sevens ≡ 7 ∷ 8 ∷ 7 ∷ [])
loud = refl , refl

-- The open choice itself isn't paid for, so the limit is one too high. The answer 1 has
-- price 3 and comes in the round up to 2.
unpaid : (found (sides 1 (defer 1 [] deep)) ≡ 1 ∷ []) × (band 1 0 [] deep ≡ [])
unpaid = refl , refl
