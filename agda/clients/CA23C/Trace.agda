{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23C, the next q transitions of a session as a caller could note them: whether the
-- search is over, then for each transition the answer that it gives, or that it gives
-- none, and whether the search is over after it.
--
-- `read` answers a request from such notes alone, without the session. CA23C.Exact shows
-- that this is what `more` answers. So the notes are all that a caller can learn.
module CA23C.Trace where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA13D.Arithmetic using (_-_)
open import CA19J.Runs using (stepped; used-by)

private variable
  A : Set

data Trace (A : Set) : Set where
  ended  : Trace A                 -- the search is over
  going  : Trace A                 -- it isn't, and the notes end here
  silent : Trace A → Trace A       -- a transition without an answer
  yields : A → Trace A → Trace A   -- a transition with this one

-- One transition gives no answer or one (`CA23C.Exact.one-step`).
add : List A → Trace A → Trace A
add []      t = silent t
add (v ∷ _) t = yields v t

trace : Nat → Session A → Trace A
told  : Status → Nat → Session A → Trace A
trace q x = told (state-of x) q x
told exhausted q       x = ended
told cut       zero    x = going
told cut       (suc q) x = on (stepped 1 x)
  where
  on : List _ × Session _ → Trace _
  on (vs , y) = add vs (trace q y)

shows : Trace A → Status
shows ended        = exhausted
shows going        = cut
shows (silent _)   = cut
shows (yields _ _) = cut

------------------------------------------------------------------------
-- A request, answered from the notes

record Read (A : Set) : Set where
  constructor reading
  field
    found : List A
    made  : Nat          -- transitions
    rest  : Trace A
open Read public

one-more : Read A → Read A
one-more (reading vs m t) = reading vs (suc m) t

with-answer : A → Read A → Read A
with-answer v (reading vs m t) = reading (v ∷ vs) (suc m) t

read : (wanted quota : Nat) → Trace A → Read A
read zero    w       t            = reading [] zero t
read (suc k) zero    t            = reading [] zero t
read (suc k) (suc w) ended        = reading [] zero ended
read (suc k) (suc w) going        = reading [] zero going
read (suc k) (suc w) (silent t)   = one-more (read (suc k) w t)
read (suc k) (suc w) (yields v t) = with-answer v (read k w t)

------------------------------------------------------------------------
-- What a caller sees: requests that are fixed beforehand

Shown : Set → Set
Shown A = List A × Status

replies : List Request → Session A → List (Shown A)
replies []       x = []
replies (r ∷ rs) x = on (more r x)
  where
  on : List _ × Session _ → List (Shown _)
  on (vs , y) = (vs , state-of y) ∷ replies rs y

replies-from : List Request → Trace A → List (Shown A)
replies-from []                          t = []
replies-from ((k answers-within w) ∷ rs) t = on (read k w t)
  where
  on : Read _ → List (Shown _)
  on (reading vs _ u) = (vs , shows u) ∷ replies-from rs u

------------------------------------------------------------------------
-- The caller who sees most: each request may depend on all replies so far, and a reply says
-- what it cost.

record Reply (A : Set) : Set where
  constructor reply
  field
    answers : List A
    status  : Status
    cost    : Nat

data Plan (A : Set) : Set where
  stop : Plan A
  asks : Request → (Reply A → Plan A) → Plan A

least : Nat → Nat → Nat
least zero    b       = zero
least (suc a) zero    = zero
least (suc a) (suc b) = suc (least a b)

-- What a request takes from the budget: its quota, or what it made, or anything between.
Charge : Set
Charge = (quota made : Nat) → Nat

Fair : Charge → Set
Fair c = (quota made : Nat) → made ≤ quota → (made ≤ c quota made) × (c quota made ≤ quota)

by-quota by-work : Charge
by-quota quota made = quota
by-work  quota made = made

watched : Charge → (budget : Nat) → Plan A → Session A → List (Reply A)
watched c b stop                             x = []
watched c b (asks (k answers-within w) next) x = on (more r x)
  where
  r = k answers-within least w b
  on : List _ × Session _ → List (Reply _)
  on (vs , y) = reply vs (state-of y) (used-by r x) ∷ watched c (b - c (least w b) (used-by r x)) (next (reply vs (state-of y) (used-by r x))) y

watched-from : Charge → (budget : Nat) → Plan A → Trace A → List (Reply A)
watched-from c b stop                             t = []
watched-from c b (asks (k answers-within w) next) t = on (read k (least w b) t)
  where
  on : Read _ → List (Reply _)
  on (reading vs m u) = reply vs (shows u) m ∷ watched-from c (b - c (least w b) m) (next (reply vs (shows u) m)) u

------------------------------------------------------------------------
-- The requests that show all of it: a look, and then one transition at a time

ones : Nat → List Request
ones zero    = []
ones (suc q) = (1 answers-within 1) ∷ ones q

steps : Nat → List Request
steps q = (0 answers-within 0) ∷ ones q

-- The notes, from what these requests show.
noted     : List (Shown A) → Trace A
noted-now : Status → List (Shown A) → Trace A
noted []               = going
noted ((_ , st) ∷ rs)  = noted-now st rs
noted-now exhausted rs               = ended
noted-now cut       []               = going
noted-now cut       ((vs , st) ∷ rs) = add vs (noted-now st rs)

-- Shorter notes.
up-to : Nat → Trace A → Trace A
up-to q       ended        = ended
up-to q       going        = going
up-to zero    (silent t)   = going
up-to zero    (yields v t) = going
up-to (suc q) (silent t)   = silent (up-to q t)
up-to (suc q) (yields v t) = yields v (up-to q t)
