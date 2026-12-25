{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13I, small cases by hand: what may differ between two states, what may
-- not, three contracts that are each too weak, and two families for the cache.
module CA13I.Controls where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime
open import CA13I.Keys
open import CA13I.Replay
open import CA13I.Cache

a b c : ID
a = []
b = left []
c = right []

-- `a` is met again on the right; `c` isn't in the tree.
small : Tree Nat
small = choice a (ret 0) (choice b (choice a (ret 1) (ret 2)) (ret 3))

------------------------------------------------------------------------
-- What may differ: the order, an older decision of the same key, and other keys

one two : Decisions
one = (a , true) ∷ (b , false) ∷ []
two = (c , false) ∷ (b , false) ∷ (a , true) ∷ (a , false) ∷ []

they-agree : Agree (keys small) one two
they-agree = refl , refl , refl , tt

not-the-same : one ≡ two → ⊥
not-the-same e = absurd (cong size e)
  where
  size : Decisions → Nat
  size []      = 0
  size (_ ∷ δ) = suc (size δ)
  absurd : 2 ≡ 4 → ⊥
  absurd ()

used : search 0 one small ≡ search 0 two small
used = same-search 0 small {one} {two} they-agree
its-result : search 0 two small ≡ outcome (2 ∷ []) exhausted
its-result = refl

-- What may not: a key that is read. So neither key can be left out of the list.
three : Decisions
three = (a , true) ∷ (b , true) ∷ []

private
  first-answer : Outcome Nat → Nat
  first-answer (outcome [] _)      = 0
  first-answer (outcome (x ∷ _) _) = x

another-answer : search 0 one small ≡ search 0 three small → ⊥
another-answer e = absurd (cong first-answer e)
  where
  absurd : 2 ≡ 3 → ⊥
  absurd ()

without-b : ({δ ε : Decisions} → Agree (a ∷ []) δ ε → search 0 δ small ≡ search 0 ε small) → ⊥
without-b h = another-answer (h {one} {three} (refl , tt))

-- The list is too long for some states: with `a` decided to the left nobody asks for `b`.
too-careful : (search 0 ((a , false) ∷ (b , false) ∷ []) small ≡ search 0 ((a , false) ∷ (b , true) ∷ []) small)
            × (Agree (keys small) ((a , false) ∷ (b , false) ∷ []) ((a , false) ∷ (b , true) ∷ []) → ⊥)
too-careful = refl , λ { (_ , () , _) }

------------------------------------------------------------------------
-- The fuel can't be dropped from the key, unless the kept result was exhausted

without-fuel : ((n m : Nat) (δ : Decisions) → search n δ small ≡ search m δ small) → ⊥
without-fuel h = absurd (cong status (h 0 2 []))
  where
  absurd : cut ≡ exhausted → ⊥
  absurd ()

-- Both are cut here, so even an equal status isn't enough.
both-cut : (search 0 [] small ≡ outcome [] cut) × (search 1 [] small ≡ outcome (0 ∷ []) cut)
both-cut = refl , refl

more-fuel : search 2 [] small ≡ search 9 ((c , true) ∷ []) small
more-fuel = reusable 2 9 small {[]} {(c , true) ∷ []} tt tt (refl , refl , refl , tt)

------------------------------------------------------------------------
-- Going on after a kept result. The continuation reads `c`, which `coin` doesn't,
-- and `a`, which `coin` decides.

coin : Tree Nat
coin = choice a (ret 0) (ret 1)

reads-c reads-a : Nat → Tree Nat
reads-c v = choice c (ret v) (ret (10 + v))
reads-a v = choice a (ret v) (ret (10 + v))

old new : Decisions
old = (c , false) ∷ []
new = (c , true) ∷ []

coin-agrees : Agree (keys coin) old new
coin-agrees = refl , tt

good : replay new reads-c (traced 1 old coin) ≡ search 1 new (coin >>=ᵀ reads-c)
good = sym (replay-elsewhere 1 coin reads-c {old} {new} coin-agrees)
its-answers : search 1 new (coin >>=ᵀ reads-c) ≡ outcome (10 ∷ 11 ∷ []) exhausted
its-answers = refl

-- 1. The whole final state is kept, so the decisions of the OLD place come with it.
stale : replay old reads-c (traced 1 old coin) ≡ outcome (0 ∷ 1 ∷ []) exhausted
stale = refl

-- 2. The values are kept without the decisions that they rest on: `a` is chosen again.
forgetful : {A : Set} → Outcome (Trace A) → Outcome (Trace A)
forgetful = on-answers λ x → trace (value x) [] (spare x)

shared-answers : search 2 [] (coin >>=ᵀ reads-a) ≡ outcome (0 ∷ 11 ∷ []) exhausted
shared-answers = refl
forgotten : replay [] reads-a (forgetful (traced 2 [] coin)) ≡ outcome (0 ∷ 10 ∷ 1 ∷ 11 ∷ []) exhausted
forgotten = refl

-- 3. The fuel is kept as it was given, and not as it was left.
refuelled : {A : Set} → Nat → Outcome (Trace A) → Outcome (Trace A)
refuelled n = on-answers λ x → trace (value x) (made x) n

cut-answers : search 1 [] (coin >>=ᵀ reads-c) ≡ outcome [] cut
cut-answers = refl
too-much : replay [] reads-c (refuelled 1 (traced 1 [] coin)) ≡ outcome (0 ∷ 10 ∷ 1 ∷ 11 ∷ []) exhausted
too-much = refl

------------------------------------------------------------------------
-- Families for the cache

key : Nat → ID
key zero    = []
key (suc n) = false ∷ key n

-- Level n + 1 is a choice between two uses of level n. As a tree it has 2ⁿ leaves.
ladder : Nat → Graph Nat
ladder zero    = leaf 7 ∷ []
ladder (suc n) = branch (key n) 0 0 ∷ ladder n

-- Asks for key n, …, key 0 in turn, and answers with key 0's decision.
reader : Nat → Graph Nat
reader zero    = branch (key 0) 0 1 ∷ leaf 0 ∷ leaf 1 ∷ []
reader (suc n) = branch (key (suc n)) 0 0 ∷ reader n

-- Decides all those keys first, each both ways, and then reads them. The reader is one
-- shared part, but it depends on everything that was decided above it.
onto : Nat → Graph Nat → Graph Nat
onto zero    g = g
onto (suc n) g = branch (key n) 0 0 ∷ onto n g

revisits : Nat → Graph Nat
revisits zero    = leaf 7 ∷ []
revisits (suc n) = onto (suc n) (reader n)

-- No part is used twice: the right side of each choice is a leaf of its own.
comb : Nat → Graph Nat
comb zero    = leaf 0 ∷ []
comb (suc n) = branch (key n) 1 0 ∷ leaf (suc n) ∷ comb n

-- One part is reached at two depths, so with two amounts of fuel.
detour : Graph Nat
detour = branch a 1 0 ∷ branch b 0 0 ∷ branch c 0 1 ∷ leaf 0 ∷ leaf 1 ∷ []

-- Two requests to one table
twice : (g : Graph Nat) → (n m : Nat) → Decisions → Decisions → Tally
twice g n m δ ε = shareᴸ (ask g (empty g) none-yet 0 n δ) λ r → spent (ask g (cache r) none-yet 0 m ε)

shared-coin : Graph Nat
shared-coin = branch a 0 1 ∷ leaf 0 ∷ leaf 1 ∷ []

-- The first request finds an empty table. The counts are the second's: a hit for another list
-- that answers alike, and misses only for a changed answer or for another fuel.
second-hit : twice shared-coin 1 1 one two ≡ tally 1 0 1 1
second-hit = refl
second-miss : (twice shared-coin 1 1 one new ≡ tally 0 3 2 2) × (twice shared-coin 1 0 [] [] ≡ tally 0 1 2 1)
second-miss = refl , refl

-- `c` is asked for with fuel 2 on the left and with fuel 1 twice on the right: one hit, not two.
two-depths : work detour 3 [] ≡ tally 1 8 12 5
two-depths = refl

-- For each family: comparisons of keys and keys kept, before the first request; then
-- the requests with the table; then the nodes and the lookups without it.
costs : Graph Nat → Nat → (Nat × Nat) × (Tally × Plain)
costs g n = prepared g , work g n [] , uncached n [] (tree g 0)

ladder-costs : (costs (ladder 5) 5 ≡ ((30 , 15) , tally 5 6 30 5 , plain 63 31))
             × (costs (ladder 10) 10 ≡ ((210 , 55) , tally 10 11 110 10 , plain 2047 1023))
ladder-costs = refl , refl

revisits-costs : (costs (revisits 2) 2 ≡ ((11 , 7) , tally 2 11 27 12 , plain 15 11))
               × (costs (revisits 4) 4 ≡ ((66 , 26) , tally 14 47 237 274 , plain 95 79))
               × (costs (revisits 6) 6 ≡ ((197 , 57) , tally 62 191 1467 4682 , plain 511 447))
revisits-costs = refl , refl , refl

comb-costs : costs (comb 10) 10 ≡ ((165 , 55) , tally 0 21 65 0 , plain 21 10)
comb-costs = refl
