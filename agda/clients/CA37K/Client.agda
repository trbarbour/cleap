{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K, the part that runs: CA36K's client and queue with a memory beside them. The client is as it was, with its questions, payments and looks.
-- After each move that can pay, the limits are read once more from its ledger, together with what was noted before. If these limits meet, nothing is
-- paid any more, and the solves of later moves are left over.
module CA37K.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (ledger)
open import CA35K.Record using (Kept-under)
open import CA36K.Right using (module Grouped)
open import CA37K.Recall

private variable
  n : Nat

module Remembering (how : Kept-under) (which : Choice n) (more : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Grouped how which more meet number xs ns steps period public

  ledger-in : State → Ledger n
  ledger-in s = ledger (fst (ledger-of (client s)))

  record Both : Set where
    constructor both
    field
      itself  : State
      seen : Look n
      left : Nat          -- solves of moves that came after the limits met
  open Both public

  -- One look, beside the best limits that the client has
  reading : State → Look n → Look n
  reading s L = looked which ns (look-is (narrower (between L) (best (client s))) (memory L)) (ledger-in s)

  opened-with : State → Both
  opened-with s = both s (reading s (look-is (best (client s)) (nothing-yet (ledger-in s)))) 0

  credit : Move → Nat
  credit (turns (first a))  = a
  credit (turns (second a)) = a
  credit (turns (offer _))  = 0
  credit (group a)          = a

  -- An offer pays nothing, so there is nothing to read after it.
  after-move : Move → State → Look n → Nat → Both
  after-move (turns (offer _)) s L l = both s L l
  after-move _                 s L l = both s (reading s L) l

  one : Move → Both → Both
  one w (both s L l) = choose (meets (between L)) (both s L (credit w + l)) (after-move w (move w s) L l)

  all : List Move → Both → Both
  all []       b = b
  all (w ∷ ws) b = all ws (one w b)

  started : Hints n → Both
  started zs = opened-with (begin zs)
