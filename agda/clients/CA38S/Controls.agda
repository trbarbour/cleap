{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38S, closed cases with numbers written by hand. As in CA37R's, nothing counts before this client: only the single blocks are known, and the
-- limits are 0 and their sum.
module CA38S.Controls where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; fresh)
open import CA32D.Many using (if-gaining)
open import CA33D.Classes using (all-singles)
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; ledger ; answers ; limits ; paid)
open import CA37E.Chain using (chain)
open import CA37F.Controls using (two-are-enough)
open import CA37R.Client using (at-least-with)
import CA37R.Controls as Before
open import CA37R.Parts using (parts)
open import CA38E.Evidence using (best)
open import CA38S.Client
open import CA38S.Gather

private variable
  j n : Nat

-- The limits, the different fives in the book, the best pivot, the pairs, triples and fours that were paid, and the parts of the direct count
record Seen : Set where
  constructor is-seen
  field
    between                : Limits
    entries best-pivot     : Nat
    threes-paid fours-paid : Nat
    directly               : Maybe (List Before.Region)
open Seen public

module _ (as : Family (Block j) n) where
  open Resolve if-gaining by-frequency as (each tuples as)

  start : Phase j n
  start = begin (fresh (each tuples as)) (from-to 0 (all-singles (each tuples as))) []

  after : List Budget → Phase j n
  after gs = turns gs start

  count : List Budget → Seen
  count gs = of-phase (after gs)
    where
    all-of : List _ → List Before.Region
    all-of []       = []
    all-of (p ∷ ps) = Before.region p ∷ all-of ps
    of-phase : Phase j n → Seen
    of-phase (adding s)       = is-seen (limits s) 0 0 (size (paid s)) (size (answers s)) nothing
    of-phase (gathering s G)  = is-seen (limits-with (each tuples as) s (book G)) (size (book G)) (best (book G)) (size (paid s)) (size (answers s)) nothing
    of-phase (counting s G c) = is-seen (limits-now (each tuples as) (counting s G c)) (size (book G)) (best (book G)) (size (paid s)) (size (answers s)) (just (all-of (parts c)))

-- Budgets for pairs and triples, certificates, fours and direct solves
_,_,,_,_ : Nat → Nat → Nat → Nat → Budget
_,_,,_,_ = budget

------------------------------------------------------------------------
-- 1. One tuple, six times. The sum takes 6 - 15 + 20 - 15 = -4. Six choices of five share the tuple, and a block is in five of these. With 5 the lower limit
-- is 1, and that is the number. There is no four and no direct solve.

six-points : Family (Block 3) 6
six-points = five-points , snd five-points

by-the-pivot : (count six-points (100 , 100 ,, 0 , 1 ∷ []) ≡ is-seen (from-to 1 1) 6 5 15 0 (just (Before.shut-with 1 1 ∷ []))) × (by-table six-points ≡ 1)
by-the-pivot = refl , refl

-- One certificate, which is where CA37R stops, gives -4 + 1. The limit stays 0.
by-the-first : count six-points (100 , 1 ,, 0 , 0 ∷ []) ≡ is-seen (from-to 0 6) 1 1 15 0 nothing
by-the-first = refl

------------------------------------------------------------------------
-- 2. What must not be added up. The state after the pairs, its certificates, and the lower limit for a total

private
  six : State 6
  six = state-of (start six-points)
    where
    open Resolve if-gaining by-frequency six-points (each tuples six-points)
    state-of : Phase 3 6 → State 6
    state-of p = on (turn (100 , 0 ,, 0 , 0) p)
      where
      on : Phase 3 6 → State 6
      on (adding s)       = s
      on (gathering s _)  = s
      on (counting s _ _) = s

after-first second-time : Gathered 6
after-first = gather 100 (certificates (each tuples six-points) six) nothing-yet
second-time = gather 100 (certificates (each tuples six-points) six) (gathered 0 (book after-first))

with-total : Nat → Nat
with-total e = at-least-with e (each tuples six-points) (ledger six) (answers six)

-- All six entries are right, but no block is in all of them. With 6 the limit would be 2.
not-all-entries : (size (book after-first) ≡ 6) × (with-total 6 ≡ 2)
not-all-entries = refl , refl

-- The same certificates a second time change nothing. If each time counted, the limit would be 6.
not-twice : (best (book second-time) ≡ 5) × ((size (book second-time) ≡ 6) × (with-total (best (book after-first) + best (book second-time)) ≡ 6))
not-twice = refl , refl , refl

------------------------------------------------------------------------
-- 3. Stop and go on. 2 certificates, then 3, then the others

in-parts-too : (count six-points (100 , 2 ,, 0 , 0 ∷ 0 , 3 ,, 0 , 0 ∷ []) ≡ count six-points (100 , 5 ,, 0 , 0 ∷ []))
             × (count six-points (100 , 2 ,, 0 , 0 ∷ 0 , 3 ,, 0 , 0 ∷ 0 , 95 ,, 0 , 1 ∷ []) ≡ count six-points (100 , 100 ,, 0 , 1 ∷ []))
in-parts-too = refl , refl

-- Without a budget for evidence nothing is gathered. The next turn can still begin.
later : (count six-points (100 , 0 ,, 0 , 0 ∷ []) ≡ is-seen (from-to 0 6) 0 0 15 0 nothing)
      × (count six-points (100 , 0 ,, 0 , 0 ∷ 0 , 100 ,, 0 , 1 ∷ []) ≡ count six-points (100 , 100 ,, 0 , 1 ∷ []))
later = refl , refl

------------------------------------------------------------------------
-- 4. As CA37R, if there is no more to gather

-- One five: eight is the number, and eleven solves show it.
one-five : (count two-are-enough (100 , 100 ,, 100 , 0 ∷ []) ≡ is-seen (from-to 8 18) 1 1 15 0 nothing)
         × (count two-are-enough (100 , 100 ,, 100 , 11 ∷ []) ≡ is-seen (from-to 8 8) 1 1 15 0 (just (Before.open-with 8 8 11 ∷ [])))
one-five = refl , refl

-- The chain has no certificate though five share a tuple. The fours are paid, five are named, and 26 solves give the number. One fewer doesn't.
no-certificate : (count (chain false) (100 , 100 ,, 100 , 26 ∷ []) ≡ is-seen (from-to 16 16) 0 0 20 5 (just (Before.open-with 16 16 26 ∷ [])))
               × (count (chain false) (100 , 100 ,, 100 , 25 ∷ []) ≡ is-seen (from-to 15 20) 0 0 20 5 (just (Before.open-with 15 20 25 ∷ [])))
no-certificate = refl , refl

-- Four blocks in a ring: one four, and the sum is the number.
the-sum-is-enough : count in-a-ring (100 , 100 ,, 100 , 100 ∷ []) ≡ is-seen (from-to 7 7) 0 0 10 1 nothing
the-sum-is-enough = refl
