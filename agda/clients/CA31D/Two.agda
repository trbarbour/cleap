{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D, what computes: a smaller upper limit for a union, from what a member shares with
-- two earlier ones. If A and B come before X, then X brings at most its own number, less
-- X∩A and X∩B, plus what is in all three. So low numbers of pairs are taken off, and a HIGH
-- number of the triple is added again. One earlier member alone is always a choice as well.
-- For each member only its best choice counts. Choices are never added up.
module CA31D.Two where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; everyone ; same)
open import CA30E.Plan using (Plan ; in-order ; parts)
open import CA30R.Ledger
open import CA30R.Spend using (State ; state ; left ; ledger ; triple ; module Solve)

private variable
  m n : Nat

------------------------------------------------------------------------
-- 1. What is known of a member X and the ones before it

-- An earlier member, with the cell of it and X
Near : Nat → Set
Near n = Var n × Cell n

-- Those that share something with X for certain. The others can't make the limit smaller.
near : Ledger n → Family (Var n) m → Var n → List (Near n)
near {m = zero}  t _        x = []
near {m = suc m} t (ps , a) x = if-some (look t a x) (near t ps x)
  where
  if-some : Cell _ → List (Near _) → List (Near _)
  if-some c as = by (low c)
    where
    by : Nat → List (Near _)
    by zero    = as
    by (suc _) = (a , c) ∷ as

-- The number of a triple that was solved, if it is smaller than z
known-third : Var n → List (Var n × Nat) → Nat → Nat
known-third a []             z = z
known-third a ((b , v) ∷ ts) z = known-third a ts (choose (same a b) (smaller v z) z)

-- At most this is in A, B and X. Without a solved triple it is the smallest of the three pairs.
possible : Ledger n → Near n → Near n → Nat
possible t (a , p) (b , q) = known-third b (thirds p) (known-third a (thirds q) (smaller (high (look t a b)) (smaller (high p) (high q))))

------------------------------------------------------------------------
-- 2. The best choice of one or two earlier members

largest-low : List (Near n) → Nat
largest-low []             = 0
largest-low ((_ , c) ∷ as) = larger (low c) (largest-low as)

-- The triple is looked up only if the two pairs together are more than the best so far.
with-two : Ledger n → Near n → Near n → Nat → Nat
with-two t a b best = by (both ≤ᵇ best)
  where
  both = low (snd a) + low (snd b)
  by : Bool → Nat
  by true  = best
  by false = larger best (both - possible t a b)

seconds : Ledger n → Near n → List (Near n) → Nat → Nat
seconds t a []       best = best
seconds t a (b ∷ bs) best = seconds t a bs (with-two t a b best)

firsts : Ledger n → List (Near n) → Nat → Nat
firsts t []       best = best
firsts t (a ∷ as) best = firsts t as (seconds t a as best)

discount-of : Ledger n → List (Near n) → Nat
discount-of t as = firsts t as (largest-low as)

discount : Ledger n → Family (Var n) m → Var n → Nat
discount t ps x = discount-of t (near t ps x)

savings : Ledger n → Family (Var n) m → Nat
savings {m = zero}  t _        = 0
savings {m = suc m} t (ps , x) = savings t ps + discount t ps x

-- CA30R's lower limit, and the new upper one, along the same plan
two-limits : Family Nat n → Ledger n → Plan 0 n → Limits
two-limits {n} ns t P = from-to (lowest (limits-with ns t P)) (parts ns - savings t (in-order P (everyone n)))

------------------------------------------------------------------------
-- 3. Triples that are worth a solve. The promise is what two pairs would take off if the triple
-- had only what is certain. No answer can be better. So for each member the best promise comes
-- first, and when a promise isn't above the best choice so far, the rest needn't be solved.

record Wanted (n : Nat) : Set where
  constructor wanted
  field
    earlier later : Var n
    both promise  : Nat      -- the two pairs together, and without what is certain
open Wanted public

insert-wanted : Wanted n → List (Wanted n) → List (Wanted n)
insert-wanted w []       = w ∷ []
insert-wanted w (v ∷ vs) = by (promise w < promise v)
  where
  by : Bool → List (Wanted _)
  by true  = v ∷ insert-wanted w vs
  by false = w ∷ v ∷ vs

module _ (ns : Family Nat n) (t : Ledger n) (x : Var n) (best : Nat) where

  -- `near` lists the newest first, so b comes before a in the plan.
  if-promising : Near n → Near n → List (Wanted n) → List (Wanted n)
  if-promising a b ws = by (sum ≤ᵇ best)
    where
    sum = low (snd a) + low (snd b)
    put : Nat → List (Wanted n)
    put p = choose (p ≤ᵇ best) ws (insert-wanted (wanted (fst b) (fst a) sum p) ws)
    by : Bool → List (Wanted n)
    by true  = ws
    by false = put (sum - certain ns t (fst b) (fst a) x)

  wanted-with : Near n → List (Near n) → List (Wanted n) → List (Wanted n)
  wanted-with a []       ws = ws
  wanted-with a (b ∷ bs) ws = if-promising a b (wanted-with a bs ws)

  all-wanted : List (Near n) → List (Wanted n)
  all-wanted []       = []
  all-wanted (a ∷ as) = wanted-with a as (all-wanted as)

------------------------------------------------------------------------
-- 4. Solving them

record Progress (n : Nat) : Set where
  constructor progress
  field
    saved : Nat             -- what is taken off now
    now   : State n
open Progress public

module Settle {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (goal : Nat) where

  of-three : Var n → Var n → Var n → Nat
  of-three a b x = number (meet (meet (at xs a) (at xs b)) (at xs x))

  -- For one member. It stops when `goal` is reached: then the limits meet.
  settle : Var n → (best : Nat) → List (Wanted n) → Progress n → Progress n
  settle x best []       s                          = s
  settle x best (w ∷ ws) s@(progress _ (state zero _)) = s
  settle x best (w ∷ ws) (progress saved (state (suc k) t)) = by ((goal ≤ᵇ saved) || (promise w ≤ᵇ best))
    where
    with-best : Nat → Nat → Progress n
    with-best v b = settle x b ws (progress (saved + (b - best)) (state k (triple-solved t (earlier w) (later w) x v)))
    with-number : Nat → Progress n
    with-number v = with-best v (larger best (both w - v))
    by : Bool → Progress n
    by true  = progress saved (state (suc k) t)
    by false = with-number (of-three (earlier w) (later w) x)

  settle-member : Family (Var n) m → Var n → Progress n → Progress n
  settle-member ps x s@(progress _ (state _ t)) = by (near t ps x)
    where
    with-best : List (Near n) → Nat → Progress n
    with-best as b = settle x b (all-wanted ns t x b as) s
    by : List (Near n) → Progress n
    by as = with-best as (discount-of t as)

  settle-all : Family (Var n) m → Progress n → Progress n
  settle-all {m = zero}  _        s = s
  settle-all {m = suc m} (ps , x) s = settle-member ps x (settle-all ps s)

------------------------------------------------------------------------
-- 5. All of it. CA30R's way comes first, with the whole allowance. What it has left is for the
-- triples of section 3. They don't change a pair, so the plan stays the same.

module Both {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Solve meet number xs ns

  record Result : Set where
    constructor result
    field
      unspent : Nat         -- what CA30R's way left
      final   : Run
  open Result public

  met : Limits → Bool
  met k = highest k ≤ᵇ lowest k

  finish : Run → Result
  finish r@(run-of s k) = result (left s) (by (met k))
    where
    again : Plan 0 n → Limits → State n → Run
    again P k s = run-of s (narrower k (two-limits ns (ledger s) P))
    more-solves : Plan 0 n → Limits → Bool → Run
    more-solves P k true  = run-of s k
    more-solves P k false = again P k (now (Settle.settle-all meet number xs ns (parts ns - lowest k) (in-order P (everyone n)) (progress (savings (ledger s) (in-order P (everyone n))) s)))
    before : Plan 0 n → Limits → Run
    before P k = more-solves P k (met k)
    with-plan : Plan 0 n → Run
    with-plan P = before P (narrower k (two-limits ns (ledger s) P))
    by : Bool → Run
    by true  = r
    by false = with-plan (planned (ledger s))

  solve : Nat → Result
  solve allowed = finish (run allowed)

-- The single members are numbered first.
module Tighter {X : Set} (meet : X → X → X) (number : X → Nat) where

  tighter : Nat → Family X n → Limits
  tighter allowed xs = from (each number xs)
    where
    from : Family Nat _ → Limits
    from ns = Solve.Run.known (Both.Result.final (Both.solve meet number xs ns allowed))

module Blocks {j : Nat} = Tighter {Block j} joint tuples
