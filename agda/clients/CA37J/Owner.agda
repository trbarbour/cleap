{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37J, one owner of a stored search, for any `Queries`. It keeps the latest text, and the
-- number of transitions that a reopening has to be allowed. So its user doesn't handle either:
--
--   a command that gives a text to store moves the owner on;
--   any other leaves it as it was, and it can be used again;
--   a command that names another text than the latest one isn't performed (`not-latest`).
--
-- The owner lives in one process, and one command comes after the other. What happens if that
-- process ends, or if two of them have the same text, isn't covered here. CA37J.OwnerRight has the
-- proofs.
module CA37J.Owner where

open import Kics.Base
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol; same)
open import CA22M.Client using (Shown; Event)
open import CA22M.Exact using (calls)
open import CA35I.Whole using (pages; last-number; lines-in; text-in)
open import Saved.Header using (as-stored)
open import Saved.Opening using (Queries)
open import Saved.Replies

data Held : Set where
  nothing-yet : Held
  holding     : (latest : List Symbol) (number : Nat) → Held

-- As many transitions as the owner knows to be needed, or calls that the user gives. Fewer than
-- needed are allowed to be given: then there is no page, and the cost is bounded.
data Allowance : Set where
  as-needed : Allowance
  given     : List Nat → Allowance

record Command : Set where
  constructor command
  field
    store     : Keeping
    limit     : Nat                          -- on the text
    allowance : Allowance
    believed  : Maybe (List Symbol)          -- the text that the user takes for the latest, if they say
    wanted    : List Request

allowed : Allowance → Nat → List Nat
allowed as-needed  n = n ∷ []
allowed (given ws) n = ws

-- Not a pair: Agda would take one apart where it is used, and run the search again for each part.
data Done (Q : Queries) : Set where
  shows      : Reply Q → Held → Done Q
  not-latest : Done Q                     -- nothing was done

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Command

  next : Held → Reply Q → Held
  next held r = by held (text-in r)
    module Next where
    by : Held → Maybe (List Symbol) → Held
    by held          nothing  = held
    by nothing-yet   (just t) = holding t (last-number 0 (lines-in r))
    by (holding _ n) (just t) = holding t (last-number n (lines-in r))

  keeping : Held → Reply Q → Done Q
  keeping held r = shows r (next held r)

  is-latest : Maybe (List Symbol) → List Symbol → Bool
  is-latest nothing  latest = true
  is-latest (just t) latest = same t latest

  if-latest : Bool → Held → Reply Q → Done Q
  if-latest true  held r = keeping held r
  if-latest false _    _ = not-latest

  perform : Held → Command → Done Q
  perform nothing-yet           (command h limit a nothing  rs) = keeping nothing-yet (reply Q (begin h first q (pages rs)))
  perform nothing-yet           (command h limit a (just _) rs) = not-latest
  perform held@(holding text n) (command h limit a b rs)        = if-latest (is-latest b text) held (reply Q (go-on h limit as-stored q text (calls (allowed a n) ++ pages rs)))

  held-after : Held → Done Q → Held
  held-after _    (shows _ held) = held
  held-after held not-latest     = held

  shown-by : Done Q → List (Shown (Queries.Answer Q))
  shown-by (shows r _) = lines-in r
  shown-by not-latest  = []

  gave : Done Q → Maybe (List Symbol)
  gave (shows r _) = text-in r
  gave not-latest  = nothing
