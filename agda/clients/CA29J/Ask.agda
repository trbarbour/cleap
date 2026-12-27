{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29J, the part that runs: do at least t rows win? CA28F narrows the bounds of a stopped
-- search one opened split at a time. Here the question ends the looking: as soon as the lower bound
-- is t or the upper one is below t, no more unit is spent. The reply has the verdict, the units that
-- are left and the pieces, from which a later question goes on. There is no proof here.
module CA29J.Ask where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (Decisions ; Status ; status)
open import CA14C.Program using (Keys)
open import CA19B.Plan using (Plan)
open import CA20D.Account using (account ; told-by)
open import CA23F.Interval using (Bounds ; _to_)
open import CA28F.Inspect using (Piece ; Order ; total ; widths ; pieces ; open-at ; there)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What two bounds say about a target. The numbers are compared as machine numbers.

data Verdict : Set where
  reached : Verdict                -- at least t rows win
  missed  : Verdict                -- fewer than t do
  between : Bounds → Verdict       -- not known yet

judge : (low high : Bool) → Bounds → Verdict       -- is the lower bound below t, and is the upper one?
judge false _     b = reached
judge true  true  b = missed
judge true  false b = between b

verdict : Nat → Bounds → Verdict
verdict t (a to b) = judge (a < t) (b < t) (a to b)

------------------------------------------------------------------------
-- 2. Asking. The bounds are looked at before each unit, also before the first one.

record Reply (A : Set) : Set where
  constructor reply
  field
    says   : Verdict
    credit : Nat                   -- the units that are left
    state  : List (Piece A)
open Reply public

module _ (m : Nat) (ws : Keys m) (o : Order) (t : Nat) where

  ask    : Nat → List (Piece A) → Reply A
  ask-if : Verdict → Nat → List (Piece A) → Reply A
  ask-at : Bounds → Nat → List Nat → List (Piece A) → Reply A
  ask k xs = ask-if (verdict t (total xs)) k xs
  ask-if reached     k       xs = reply reached k xs
  ask-if missed      k       xs = reply missed k xs
  ask-if (between b) zero    xs = reply (between b) 0 xs
  ask-if (between b) (suc k) xs = ask-at b k (widths xs) xs
  ask-at b k []       xs = reply (between b) (suc k) xs
  ask-at b k (v ∷ vs) xs = ask k (open-at m ws (there (o (v ∷ vs)) (v ∷ vs)) xs)

  -- With k more units
  go-on : Nat → Reply A → Reply A
  go-on k r = ask (credit r + k) (state r)

  -- A plan after a search with f units
  asked : Nat → Nat → Decisions → Plan A → Reply A
  asked k f δ p = ask k (pieces m ws f δ p)

-- The status is the search's, whatever the verdict.
search-says : Nat → Decisions → Plan A → Status
search-says f δ p = status (told-by (account f δ [] p))
