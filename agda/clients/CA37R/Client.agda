{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, what computes, second part: the last part of a count, for a ledger and safe limits that an ordinary client leaves behind. It has
-- three budgets: for pairs and triples, for fours, and for direct counting. In a turn:
--
--   1. The pairs and triples that the sum still lacks are paid, as in CA36R.
--   2. If only fours are lacking, CA37F looks for five members that share a tuple, with anchors of two. If it finds them, no four is paid, since the
--      sum with fours is too small then. How much they share goes into the lower limit.
--   3. Otherwise fours are paid, as in CA36R.
--   4. If five were found, or CA36E's verdict names five, the rest is counted directly, region by region. Named fives need not share
--      anything. The direct count doesn't mind.
--
-- The change to direct counting is final. Later turns go on with what is left of it, and their other two budgets aren't touched.
module CA37R.Client where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA30R.Spend using (Question)
open import CA32D.Many using (Choice)
open import CA33D.Classes using (Reading ; reading ; read ; all-singles)
open import CA36E.Quads
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; Stand ; ledger ; answers ; limits ; stand ; settled ; too-many ; lacks ; lacks₄ ; module Turns)
open import CA37F.Anchor using (Found ; shares ; module Stops)
open import CA37R.Parts using (Count ; whole ; begun ; direct)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. The excess

-- CA36E's lower limit, with `e` tuples more
lower-with : Nat → Nat → (pairs triples : Reading n) → Nat → Nat
lower-with e s (reading p [])      (reading r [])      q = ((s + r) + e) - (p + q)
lower-with e s (reading _ [])      (reading _ (_ ∷ _)) _ = 0
lower-with e s (reading _ (_ ∷ _)) _                   _ = 0

at-least-with : Nat → Family Nat n → Ledger n → Answers n → Nat
at-least-with e ns t st = from (all-groups t)
  where
  from : Groups 4 _ → Nat
  from g = lower-with e (all-singles ns) (read ns t (pairs-in g)) (read ns t (triples-in g)) (total (add-up ns t st (uncovered-in ns t g)))

raised : Nat → Limits → Limits
raised l k = from-to (larger (lowest k) l) (highest k)

with-excess : Family Nat n → State n → Found n → Limits
with-excess ns s f = raised (at-least-with (shares f) ns (ledger s) (answers s)) (limits s)

------------------------------------------------------------------------
-- 2. The turns

record Budget : Set where
  constructor budget
  field
    for-threes for-fours for-direct : Nat
open Budget public

data Phase (j n : Nat) : Set where
  adding   : State n → Phase j n                                         -- the sum may still give the number
  counting : State n → Maybe (Found n) → Count j → Phase j n             -- how the sum ended, and the direct count

limits-now : Phase j n → Limits
limits-now (adding s)       = limits s
limits-now (counting _ _ c) = whole c

module Resolve (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  open Stops how as ns (2 ∷ []) using (turn-unless)

  change : State n → Maybe (Found n) → Limits → Phase j n
  change s f k = counting s f (begun which as ns (ledger s) k)

  on-from : State n → Maybe (Found n) → Stand n → Phase j n
  on-from s (just f) _            = change s (just f) (with-excess ns s f)
  on-from s nothing  (too-many _) = change s nothing (limits s)
  on-from s nothing  _            = adding s

  directly : Nat → Phase j n → Phase j n
  directly b (adding s)       = adding s
  directly b (counting s f c) = counting s f (direct b c)

  turn : Budget → Phase j n → Phase j n
  turn g (adding s)           = after (turn-unless (for-threes g , for-fours g) s)
    where
    after : State n × Maybe (Found n) → Phase j n
    after (s , f) = directly (for-direct g) (on-from s f (stand s))
  turn g c@(counting _ _ _) = directly (for-direct g) c

  turns : List Budget → Phase j n → Phase j n
  turns []       p = p
  turns (g ∷ gs) p = turns gs (turn g p)

  -- `ps`: the pairs and triples that were paid before
  begin : Ledger n → Limits → List (Question n) → Phase j n
  begin t k ps = adding (Turns.begin how as ns t k ps)
