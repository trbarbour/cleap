{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, what computes, second part: CA35S's client, and in the end its limits region by region. The client, its probes
-- and its limits are as they were. Only when its limits don't meet, and the ledger has two regions or more, the limits of the regions
-- are read. They cost no solve.

module CA36D.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (ledger)
open import CA35S.Client using (module Closing)
open import CA36D.Regions using (regions ; all-in ; limits-in)

private variable
  n : Nat

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where

  -- One region tells nothing that the whole ledger doesn't tell.
  narrowed-by : List (List (Var n)) → Limits → Limits
  narrowed-by (g ∷ h ∷ gs) k = narrower k (all-in which ns t (g ∷ h ∷ gs))
  narrowed-by _             k = k

  by-region : Limits → Limits
  by-region k = choose (meets k) k (narrowed-by (regions t) k)

  -- For a caller that wants to know which regions are still open
  each-region : List (List (Var n)) → List (List (Var n) × Limits)
  each-region []       = []
  each-region (g ∷ gs) = (g , limits-in which ns t g) ∷ each-region gs

module Regional (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Closing which group meet number xs ns steps period public

  its-ledger : State → Ledger n
  its-ledger s = ledger (ledger-of (client s))

  regional : State → Limits
  regional s = by-region which ns (its-ledger s) (limits s)
