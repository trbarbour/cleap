{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17C, closed trees with results written by hand, and three ways to change over
-- that are each wrong.
module CA17C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (onto; length)
open import CA14G.Bands using (defer)
open import CA14G.Machine
open import CA14G.Workloads using (bushy; hidden)
open import CA17C.Agreement
open import CA17C.Held
open import CA17C.Pauses
open import CA17C.Switch

a b c d : ID
a = []
b = false ∷ []
c = true ∷ []
d = false ∷ false ∷ []

-- The tree itself is the seed, so the root is kept.
itself : Tree Nat → Tree Nat
itself t = t

outcomes : Nat → Nat → Nat → Tree Nat → List (Outcome Nat)
outcomes θ n m t = rounds itself [] θ m (start itself [] n t)

-- Which rounds began at the root. The first one is a kept one in this account.
at-root : Nat → Nat → State (Tree Nat) Nat → List Bool
at-root θ zero    s = []
at-root θ (suc m) s = from s ∷ at-root θ m (next itself [] θ (snd (collect itself [] (finish itself [] s))))
  where
  from : State (Tree Nat) Nat → Bool
  from (state _ _ (keeping _))   = false
  from (state _ _ (repeating _)) = true

------------------------------------------------------------------------
-- Two equal answers, of price 1 and 3. After the limits 0, 1 and 2 one choice waits.

sevens : Tree Nat
sevens = choice a (choice b (choice d (ret 7) fail) fail) (ret 7)

by-hand : List (Outcome Nat)
by-hand = outcome [] cut ∷ outcome (7 ∷ []) cut ∷ outcome [] cut ∷ outcome (7 ∷ []) exhausted ∷ []

-- With the threshold 0 it changes at the first boundary, and each 7 still comes once.
at-once : (outcomes 0 0 4 sevens ≡ by-hand) × (at-root 0 4 (start itself [] 0 sevens) ≡ false ∷ true ∷ true ∷ true ∷ [])
at-once = refl , refl

-- One choice waits and one may: it never changes.
not-above : (outcomes 1 0 4 sevens ≡ by-hand) × (at-root 1 4 (start itself [] 0 sevens) ≡ false ∷ false ∷ false ∷ false ∷ [])
not-above = refl , refl

-- After the end nothing more is found, by either search.
past-the-end : (outcomes 0 0 6 sevens ≡ outcomes 1 0 6 sevens) × (work itself [] 0 6 (start itself [] 0 sevens) ≡ work itself [] 0 4 (start itself [] 0 sevens))
past-the-end = refl , refl

------------------------------------------------------------------------
-- A complete tree: 1, 2 and 4 choices wait after the limits 0, 1 and 2

full : Tree Nat
full = bushy 3 []

waiting-counts : (length (defer 0 [] full) ≡ 1) × (length (defer 1 [] full) ≡ 2) × (length (defer 2 [] full) ≡ 4)
waiting-counts = refl , refl , refl

-- As many as the threshold are allowed, one more isn't.
equal-stays : at-root 2 4 (start itself [] 0 full) ≡ false ∷ false ∷ false ∷ true ∷ []
equal-stays = refl
one-less    : at-root 1 4 (start itself [] 0 full) ≡ false ∷ false ∷ true ∷ true ∷ []
one-less = refl

-- No answer comes after the change, and the end is reported all the same.
nothing-to-come : outcomes 1 0 4 full ≡ outcome [] cut ∷ outcome [] cut ∷ outcome [] cut ∷ outcome [] exhausted ∷ []
nothing-to-come = refl

-- `Held.bounded` can't be better: with the threshold 2 a kept round begins with 4 subtrees.
twice : held (next itself [] 2 (snd (collect itself [] (resume itself [] 100 (next itself [] 2 (snd (collect itself [] (resume itself [] 100 (start itself [] 0 full))))))))) ≡ 4
twice = refl

-- A first limit is searched before any threshold is looked at.
first-round-free : held (resume itself [] 100 (start itself [] 2 full)) ≡ 4
first-round-free = refl

------------------------------------------------------------------------
-- Pauses, and a buffer that is still full at the change

-- One transition at a time. `on` is asked for too early twice, and once with the 7 of
-- price 1 not collected: it is still there after the change.
unhurried : given itself [] 0 (go 1 ∷ on ∷ go 2 ∷ on ∷ go 9 ∷ on ∷ take ∷ go 9 ∷ on ∷ go 4 ∷ on ∷ go 9 ∷ take ∷ []) (start itself [] 0 sevens) ≡ 7 ∷ 7 ∷ []
unhurried = refl

------------------------------------------------------------------------
-- Changing over in the middle of a round. Two answers of price 1; the client has the first.

pair : Tree Nat
pair = choice a (ret 5) (ret 6)

-- The round with limit 1, after two transitions and a collection
midway : List Nat × State (Tree Nat) Nat
midway = collect itself [] (resume itself [] 2 (next itself [] 0 (snd (collect itself [] (resume itself [] 1 (start itself [] 0 pair))))))
midway-has : (fst midway ≡ 5 ∷ []) × (look itself [] (snd midway) ≡ going)
midway-has = refl , refl

finished-from : Again.State Nat → List Nat
finished-from σ = onto (Again.latest (Again.resume 100 σ)) []

-- From the last completed limit, 0, the round is searched again: 5 comes twice.
replayed : fst midway ++ finished-from (Again.restart 0 0 [] pair) ≡ 5 ∷ 5 ∷ 6 ∷ []
replayed = refl

-- As if limit 1 were completed: 6 never comes.
skipped : fst midway ++ finished-from (Again.restart 1 0 [] pair) ≡ 5 ∷ []
skipped = refl

-- The switching search does nothing at that moment.
waits-for-the-end : next itself [] 0 (snd midway) ≡ snd midway
waits-for-the-end = refl

------------------------------------------------------------------------
-- A tree that isn't the same when it is built again. The decision on `a` was made before
-- the search. The second time the choice is called `c`, so that decision isn't found.

query : ID → Tree Nat
query i = choice i (ret 1) (choice b (ret 2) (ret 3))

decided-before : Decisions
decided-before = (a , true) ∷ []

same-names : finished-from (Again.restart 0 0 decided-before (query a)) ≡ 2 ∷ 3 ∷ []
same-names = refl
other-names : finished-from (Again.restart 0 0 decided-before (query c)) ≡ 1 ∷ []
other-names = refl

------------------------------------------------------------------------
-- What the change costs: a chain of 6 choices, whose one answer has price 6

chain : Tree Nat
chain = hidden 6 0 []

kept-chain  : work itself [] 1 7 (start itself [] 0 chain) ≡ 13
kept-chain = refl
again-chain : work itself [] 0 7 (start itself [] 0 chain) ≡ 49
again-chain = refl

-- A tree that spreads out and stays wide: four such chains side by side. The threshold 3
-- is crossed, and then each round goes through all four again.
wide : Tree Nat
wide = choice a (choice b (hidden 6 0 (false ∷ b)) (hidden 6 0 (true ∷ b))) (choice c (hidden 6 0 (false ∷ c)) (hidden 6 0 (true ∷ c)))

kept-wide  : work itself [] 4 9 (start itself [] 0 wide) ≡ 55
kept-wide = refl
again-wide : work itself [] 3 9 (start itself [] 0 wide) ≡ 217
again-wide = refl
