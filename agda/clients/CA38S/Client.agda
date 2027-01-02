{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38S, what computes: CA37R's client, with all the evidence about one pivot instead of the first five that is found. A turn has four budgets:
-- for pairs and triples, for certificates, for fours, and for direct solves.
--
--   1. The pairs and triples that the sum still lacks are paid, as in CA36R.
--   2. If only fours are lacking, CA38F's certificates are gathered in CA38E's book, as many as the budget says. Nothing is solved for that.
--   3. If the book is empty, fours are paid, as in CA36R. If CA36E's verdict names five then, the rest is counted directly.
--   4. If the book has an entry, no four is paid, and the best pivot's total goes into the lower limit. The rest is counted directly if there is a budget
--      for it. Otherwise the next turn goes on gathering from where this one has stopped.
--
-- The change to direct counting is final, as in CA37R.
module CA38S.Client where

open import Kics.Base
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (Question)
open import CA32D.Many using (Choice)
open import CA36E.Quads using (Four)
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; Stand ; ledger ; answers ; limits ; stand ; settled ; too-many ; lacks ; lacks₄ ; module Turns)
open import CA37F.Anchor using (Found)
open import CA37R.Client using (at-least-with ; raised)
open import CA37R.Parts using (Count ; whole ; begun ; direct)
open import CA38E.Evidence using (Book ; best)
open import CA38F.Stream using (stream ; rows-of)
open import CA38S.Gather

private variable
  j n : Nat

record Budget : Set where
  constructor budget
  field
    for-threes for-evidence for-fours for-direct : Nat
open Budget public

data Phase (j n : Nat) : Set where
  adding    : State n → Phase j n                              -- the sum may still give the number
  gathering : State n → Gathered n → Phase j n                 -- it can't, and there may be more evidence
  counting  : State n → Gathered n → Count j → Phase j n

-- All certificates of a state, for anchors of two
certificates : Family Nat n → State n → List (Found n)
certificates ns s = stream ns (ledger s) (answers s) (rows-of ns (ledger s) (answers s) (2 ∷ []))

-- With the best pivot
limits-with : Family Nat n → State n → Book n → Limits
limits-with ns s b = raised (at-least-with (best b) ns (ledger s) (answers s)) (limits s)

limits-now : Family Nat n → Phase j n → Limits
limits-now ns (adding s)       = limits s
limits-now ns (gathering s G)  = limits-with ns s (book G)
limits-now ns (counting _ _ c) = whole c

module Resolve (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  open Turns how as ns using (threes ; fours)

  change : State n → Gathered n → Limits → Nat → Phase j n
  change s G k b = counting s G (direct b (begun which as ns (ledger s) k))

  -- With an entry in the book
  settle : Nat → State n → Gathered n → Phase j n
  settle zero      s G = gathering s G
  settle b@(suc _) s G = change s G (limits-with ns s (book G)) b

  after-fours : Nat → State n → Stand n → Phase j n
  after-fours b s (too-many _) = change s nothing-yet (limits s) b
  after-fours b s _            = adding s

  looked : Budget → State n → Gathered n → Phase j n
  looked g s (gathered _ [])        = on (fours (for-fours g) s)
    where
    on : State n → Phase j n
    on s = after-fours (for-direct g) s (stand s)
  looked g s G@(gathered _ (_ ∷ _)) = settle (for-direct g) s G

  after-threes : Budget → State n → Stand n → Phase j n
  after-threes g s (lacks₄ _ _) = looked g s (gather (for-evidence g) (certificates ns s) nothing-yet)
  after-threes g s r            = after-fours (for-direct g) s r

  turn : Budget → Phase j n → Phase j n
  turn g (adding s)       = on (threes (for-threes g) s)
    where
    on : State n → Phase j n
    on s = after-threes g s (stand s)
  turn g (gathering s G)  = settle (for-direct g) s (gather (for-evidence g) (certificates ns s) G)
  turn g (counting s G c) = counting s G (direct (for-direct g) c)

  turns : List Budget → Phase j n → Phase j n
  turns []       p = p
  turns (g ∷ gs) p = turns gs (turn g p)

  -- `ps`: the pairs and triples that were paid before
  begin : Ledger n → Limits → List (Question n) → Phase j n
  begin t k ps = adding (Turns.begin how as ns t k ps)
