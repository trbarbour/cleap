{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38K, what computes: one credit for a whole count, and a `Policy` that says what it pays for first. A solve costs one of it, whoever
-- asks: the ordinary client for a pair or a triple, CA36R's sum for fours, or direct counting. So two policies can be compared at the same credit.
--
--   straight    CA37G's direct count of all blocks, with nothing before it
--   after k     CA35S's client with at most k of the credit, and then direct counting region by region with all that is left (CA37R.Parts)
--   ordinary    CA35S's client with all of it, also for its probes, and CA36D's limits by region
--   joined      CA37R's client: pairs and triples, CA37F's look, fours unless five are found, and then direct counting
--
-- What a policy leaves over isn't spent. No parts are changed here. This module only passes the credit on.
module CA38K.First where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (smaller)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to)
open import CA30R.Spend using (Question)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (ledger)
open import CA36D.Client using (module Regional)
open import CA36D.Regions using (regions)
open import CA36F.Batch using (Plan)
open import CA36R.After using (each-question)
open import CA36R.Client using (State ; Four ; answers ; stand) renaming (ledger to its-own ; paid to in-the-sum ; module Turns to Sum)
open import CA37F.Anchor using (Found ; module Stops)
open import CA37G.Packed using () renaming (State to Direct ; low to lowest-now ; high to highest-now ; paid to solves ; turn to go-on ; unknown to from-all)
open import CA37R.Client using (Phase ; adding ; counting ; limits-now ; module Resolve)
open import CA37R.Parts using (Count ; whole ; parts ; begun ; direct ; paid-in-all)

private variable
  j n : Nat

data Policy : Set where
  straight : Policy
  after    : Nat → Policy
  ordinary : Policy
  joined   : Policy

-- How it ended. The questions are those that the ordinary client paid, or the client and the sum, the latest one first.
data Outcome (j n : Nat) : Set where
  in-one : Direct {j} → Outcome j n
  handed : List (Question n) → Ledger n → Count j → Outcome j n
  alone  : List (Question n) → Limits → Outcome j n
  summed : (before : Nat) → Phase j n → Outcome j n

state-of : Phase j n → State n
state-of (adding s)       = s
state-of (counting s _ _) = s

directly-paid : Phase j n → Nat
directly-paid (adding _)       = 0
directly-paid (counting _ _ c) = paid-in-all (parts c)

limits-at : Outcome j n → Limits
limits-at (in-one S)     = from-to (lowest-now S) (highest-now S)
limits-at (handed _ _ c) = whole c
limits-at (alone _ k)    = k
limits-at (summed _ p)   = limits-now p

-- All that was solved for two blocks or more
spent : Outcome j n → Nat
spent (in-one S)      = solves S
spent (handed qs _ c) = size qs + paid-in-all (parts c)
spent (alone qs _)    = size qs
spent (summed _ p)    = size (in-the-sum (state-of p)) + (size (answers (state-of p)) + directly-paid p)

module Run (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) (zs : Hints n) (period : Maybe Nat) where
  private
    module Client = Regional which 0 joint tuples as ns upper-first period
    module R = Resolve which how as ns
    module S = Stops how as ns (2 ∷ [])
    module T = Sum how as ns

  asked : Client.State → List (Question n)
  asked s = each-question (Client.paid s)

  -- The client with this credit
  ordinarily : (credit probes : Nat) → Client.State
  ordinarily a b = fst (Client.spend a (Client.opening zs b))

  handed-over : (total : Nat) → Client.State → Outcome j n
  handed-over a s = handed (asked s) (Client.its-ledger s) (direct (a - size (Client.paid s)) (begun which as ns (Client.its-ledger s) (Client.limits s)))

  -- CA37R's turn, where each budget is what the one before has left
  module _ (credit : Nat) (s₀ : State n) where
    for-threes : Nat
    for-threes = credit - size (in-the-sum s₀)

    for-fours : State n → Nat
    for-fours s = credit - size (in-the-sum s)

    for-direct : State n → Nat
    for-direct s = credit - (size (in-the-sum s) + size (answers s))

    in-turn : Phase j n
    in-turn = with-threes (T.threes for-threes s₀)
      where
      with-all : State n → Maybe (Found n) → Phase j n
      with-all s f = R.directly (for-direct s) (R.on-from s f (stand s))
      with-found : State n → Maybe (Found n) → Phase j n
      with-found s f = with-all (T.fours (S.left-for (for-fours s) f) s) f
      with-threes : State n → Phase j n
      with-threes s = with-found s (S.look-first (stand s) (its-own s) (answers s))

  -- With the limits that the client read, and its ledger
  sum-of : Client.State → State n
  sum-of s = T.begin (Client.its-ledger s) (Client.best (Client.client s)) (asked s)

  -- CA38K's option. The hints are pairs that share nothing, seen by position without a solve. If they separate the blocks into two regions or more, direct
  -- counting works region by region, and no choice of members across two regions is solved. Otherwise it begins at once.
  by-number : List (List (Var n)) → Policy
  by-number (_ ∷ _ ∷ _) = after 0
  by-number _           = straight

  chosen : Policy
  chosen = by-number (regions (Client.its-ledger (Client.opening zs 0)))

  run : Policy → (credit : Nat) → Outcome j n
  run straight  a = in-one (go-on a (from-all as))
  run (after k) a = handed-over a (ordinarily (smaller k a) 0)
  run ordinary  a = by (ordinarily a a)
    where
    by : Client.State → Outcome j n
    by s = alone (asked s) (Client.regional s)
  run joined    a = by (ordinarily a 0)
    where
    by : Client.State → Outcome j n
    by s = summed (size (Client.paid s)) (in-turn a (sum-of s))
