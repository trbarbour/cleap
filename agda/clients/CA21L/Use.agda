{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L, what the user of a CA19F package runs. The keys are gathered with an index.
-- `quick-indexed` is CA19F's quick report on that list. `whole-indexed` also gives the
-- solver CA19G's index, to find its unknowns by their keys. What is skipped is judged as
-- before, by the same keys.
module CA21L.Use where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune
open import CA15E.Sound using (begin)
open import CA18B.Hints using (size; key; hinted; items)
open import CA19F.Program using (Point)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19G.Index using (index)
open import CA19G.Tools
open import CA21L.Distinct

module _ (k m : Nat) where

  -- `ks` is an argument, so that it is computed once.
  report-with : (ks : List ID) → Nat → Point → Report (size ks) (Nat × Nat)
  report-with ks n P = begin (size ks) (key ks) k m (hinted (Point.sum P) n (Point.numbers P) (Point.after P) ks)

  told-with : (ks : List ID) → Report (size ks) (Nat × Nat) → List (Nat × Nat) × Told
  told-with ks R = found R , status-known (size ks) (key ks) k R

  quick-with : List ID → Nat → Point → List (Nat × Nat) × Told
  quick-with ks n P = told-with ks (report-with ks n P)

  quick-indexed : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick-indexed (hints-for n P) T = quick-with (keys-indexed P) n P
  quick-indexed plain           T = answers (search m [] T) , it-is (status (search m [] T))

  -- CA19G's search, with its index of the solver's unknowns
  whole-with : (indexed : Bool) → List ID → Nat → Point → Outcome (Nat × Nat)
  whole-with indexed ks n P = as-outcome (Walk.begun T k m (Hints.itemsᵀ T (Point.numbers P) (observePair (Point.after P)) (just n) (items (Point.sum P))))
    where
    T : Tools (Point.scope P) ks
    T = tools indexed false (Point.numbers P) ks

  whole-indexed : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-indexed (hints-for n P) T = whole-with true (keys-indexed P) n P
  whole-indexed plain           T = search m [] T

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-indexed : List (Nat × Nat) × Told
    ask-quick-indexed = quick-indexed (route o s γ) (tree o s γ)

    ask-indexed : Outcome (Nat × Nat)
    ask-indexed = whole-indexed (route o s γ) (tree o s γ)
