{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33M, the part that runs: which pages a caller asks for at CA32M's second desk, if no page may make
-- more than L transitions. The text is at T, and D transitions are wanted.
--
-- A desk that declines pages wants the number at which a page begins to be free after the replay. So the
-- last page has to begin as early as it can, and that is so if it is a full one. What isn't a multiple of
-- L is made first (`lengths`), and not last. There are then as few pages as there can be, too.
--
--   `least`     the credit, the commands and the new transitions without which D can't be made. The credit
--               has the replay in it, once;
--   `planned`   the pages for D if the budget has these three, and otherwise what they have to be;
--   `as-far`    for a caller who doesn't know how much is left: the pages that go as far as this budget
--               can go in any search (`most`).
--
-- Room, input and places aren't looked at here. How much room is needed depends on the answers.
module CA33M.Planning where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_; _*_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA21D.Checking using (smaller)
open import CA23D.Limited using (whole)
open import CA29K.Room using (larger)
open import CA32M.Moving using (Budget; budget)

-- From the last page to the first. `fuel` is no less than what is left.
fill : (fuel left longest : Nat) → List Nat → List Nat
fill-by : Bool → (fuel left longest : Nat) → List Nat → List Nat
fill zero       D L ns = ns
fill (suc fuel) D L ns = fill-by (L < D) fuel D L ns
fill-by true  fuel D L ns = fill fuel (D - L) L (L ∷ ns)
fill-by false fuel D L ns = D ∷ ns

lengths : (wanted longest : Nat) → List Nat
lengths zero      L       = []
lengths (suc _)   zero    = []
lengths D@(suc _) (suc l) = fill D D (suc l) []

-- Each asks for as many answers as transitions, so it can't stop before its last transition.
pages-for : List Nat → List Request
pages-for []       = []
pages-for (n ∷ ns) = whole n ∷ pages-for ns

record Needs : Set where
  constructor needs
  field
    credit commands allowance : Nat

least : (T D L : Nat) → Needs
least T D L = needs (T + larger T ((T + D) - L)) (suc (suc (length (lengths D L)))) D

data Planned : Set where
  nothing-left : Planned                    -- no desk is needed
  no-length    : Planned                    -- pages of 0 transitions make nothing
  short-of     : Needs → Planned
  these        : List Request → Planned

planned : (T D L : Nat) → Budget → Planned
planned T zero      L       b = nothing-left
planned T (suc _)   zero    b = no-length
planned T D@(suc _) (suc l) b = by (least T D (suc l)) b
  where
  if-any : Bool → Needs → Planned
  if-any true  n = short-of n
  if-any false n = these (pages-for (lengths D (suc l)))
  by : Needs → Budget → Planned
  by n@(needs C m P) (budget C′ P′ _ _ _ m′) = if-any ((C′ < C) || ((m′ < m) || (P′ < P))) n

-- What is free is C - T. No page begins after that, and none is longer than L.
most : (T L : Nat) → Budget → Nat
most T L (budget C P _ _ _ m) = by (C < T + T)
  where
  by : Bool → Nat
  by true  = 0
  by false = smaller (((C - T) + L) - T) (smaller ((m - 2) * L) P)

as-far : (T L : Nat) → Budget → List Request
as-far T L b = pages-for (lengths (most T L b) L)
