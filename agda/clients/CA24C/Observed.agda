{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24C, what a caller sees of a session of either store. These are CA23C's notes,
-- lists of requests and deciding callers, made with the store's own requests alone:
-- `more-in`, `state-in` and the counted request of CA11J. A specification: no program uses
-- it. CA24C.Exact has the theorems.
--
-- The budget is counted in transitions. How many requests a caller makes is another matter:
-- a request with quota 0 takes nothing from the budget, so a `Plan` may make any number.
module CA24C.Observed where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in)
open import CA13D.Arithmetic using (_-_)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; Shown; Reply; reply; Plan; stop; asks; Charge; least)

private variable
  A : Set

-- The next q transitions, asked for one at a time.
notes   : (h : Keeping) → Nat → SessionIn h A → Trace A
notes-if : (h : Keeping) → Status → Nat → SessionIn h A → Trace A
notes h q x = notes-if h (state-in h x) q x
notes-if h exhausted q       x = ended
notes-if h cut       zero    x = going
notes-if h cut       (suc q) x = on (more-in h (1 answers-within 1) x)
  where
  on : List _ × SessionIn h _ → Trace _
  on (vs , y) = add vs (notes h q y)

-- Requests that are fixed beforehand.
replies-in : (h : Keeping) → List Request → SessionIn h A → List (Shown A)
replies-in h []       x = []
replies-in h (r ∷ rs) x = on (more-in h r x)
  where
  on : List _ × SessionIn h _ → List (Shown _)
  on (vs , y) = (vs , state-in h y) ∷ replies-in h rs y

-- The caller who sees most: each request may depend on all replies so far, and a reply says
-- what it cost, as CA11J counts it.
watched-in : (h : Keeping) → Charge → (budget : Nat) → Plan A → SessionIn h A → List (Reply A)
watched-in h c b stop                             x = []
watched-in h c b (asks (k answers-within w) next) x = on (more-counted-in h (k answers-within least w b) x)
  where
  on : ReplyIn h _ → List (Reply _)
  on (reply-in vs y m) = reply vs (state-in h y) m ∷ watched-in h c (b - c (least w b) m) (next (reply vs (state-in h y) m)) y

------------------------------------------------------------------------
-- What one request for as many answers as transitions shows, read from the notes

page-of : Trace A → Shown A
page-of ended        = [] , exhausted
page-of going        = [] , cut
page-of (silent t)   = page-of t
page-of (yields v t) = (v ∷ fst (page-of t)) , snd (page-of t)
