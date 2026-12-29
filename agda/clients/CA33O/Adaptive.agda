{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33O, what computes: CA32O's reader, but the next grant isn't in a list. A policy gives it, and it
-- sees how the last request went: the last page that passed, with its question, rows, next number and both
-- flags, and, if a later one was refused, why and what its grant was.
--
-- A policy is any function, so it could ask for ever. For each question one of finitely many commands is
-- used, also if the page is refused. That is why the reader ends, and nothing else is asked of a policy.
--
-- Whoever answers may do so in another way each time, so the number of commands that are left is given to
-- them, too. A policy may ask again after a refusal. Nothing of a refused page is kept but the reason.
module CA33O.Adaptive where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import CA29O.Page
open import CA31O.Sequence
import CA32O.Schedule as Listed

data Last : Set where
  passed  : Page → Last
  refused : Refusal → (tried : Nat) → (before : Page) → Last    -- the last page that passed is before it

page-in-last : Last → Page
page-in-last (passed g)      = g
page-in-last (refused _ _ g) = g

Policy : Set
Policy = Last → Nat

Answerer : Set
Answerer = (commands-left : Nat) → Question → Page

data Taken : Set where
  _for_then_      : List Row → (grant : Nat) → Taken → Taken        -- the rows of a page that passed
  _to_again_      : Refusal → (grant : Nat) → Taken → Taken         -- a page was refused, and all is as before
  no-more-rows   : So-far → (commands : Nat) → Taken               -- under this fuel. The status is in it
  no-grant       : So-far → (commands : Nat) → Last → Taken        -- the policy gave 0. Nobody was asked
  no-command     : So-far → (wanted : Nat) → Last → Taken          -- and there are more rows

module _ (policy : Policy) (answer : Answerer) where

  run         : (commands : Nat) → Last → So-far → Taken
  run-if      : (more : Bool) → (commands : Nat) → Last → So-far → Taken
  run-by      : (grant : Nat) → (commands : Nat) → Last → So-far → Taken
  run-with    : Maybe Refusal → (less-one : Nat) → (commands : Nat) → Last → So-far → Page → Taken
  run k l s@(so-far _ _ more _) = run-if more k l s
  run-if false k l s = no-more-rows s k
  run-if true  k l s = run-by (policy l) k l s
  run-by zero    k       l s = no-grant s k l
  run-by (suc n) zero    l s = no-command s (suc n) l
  run-by (suc n) (suc k) l s = check (answer k (next-question s (suc n)))
    where
    check : Page → Taken
    check h = run-with (verdict (next-question s (suc n)) h) n k l s h
  run-with (just r) n k l s h = r to suc n again run k (refused r (suc n) (page-in-last l)) s
  run-with nothing  n k l s h = rows-of h for suc n then run k (passed h) (further s (suc n) h)

-- For one fuel, as in CA32O. The first page has length 0. It is checked, and is the first that a policy sees.
data Begun : Set where
  begun     : Taken → Begun
  not-begun : Refusal → Begun

from-zero : Policy → Answerer → (p t b c fuel start commands : Nat) → Begun
begun-if  : Policy → Answerer → Maybe Refusal → (commands : Nat) → Page → Begun
from-zero policy answer p t b c fuel start k = with-first (answer k (asks p t b c fuel start 0))
  where
  with-first : Page → Begun
  with-first g = begun-if policy answer (verdict (asks p t b c fuel start 0) g) k g
begun-if policy answer nothing  k g = begun (run policy answer k (passed g) (without-rows g))
begun-if policy answer (just r) k g = not-begun r

------------------------------------------------------------------------
-- What a transcript says

given : Taken → List Row
given (vs for _ then x)    = vs ++ given x
given (_ to _ again x)    = given x
given (no-more-rows _ _) = []
given (no-grant _ _ _)   = []
given (no-command _ _ _) = []

-- The grants of the pages that passed
realised : Taken → List Nat
realised (_ for n then x)    = n ∷ realised x
realised (_ to _ again x)    = realised x
realised (no-more-rows _ _) = []
realised (no-grant _ _ _)   = []
realised (no-command _ _ _) = []

refusals : Taken → Nat
refusals (_ for _ then x)    = refusals x
refusals (_ to _ again x)    = suc (refusals x)
refusals (no-more-rows _ _) = 0
refusals (no-grant _ _ _)   = 0
refusals (no-command _ _ _) = 0

unspent : Taken → Nat
unspent (_ for _ then x)    = unspent x
unspent (_ to _ again x)    = unspent x
unspent (no-more-rows _ k) = k
unspent (no-grant _ k _)   = k
unspent (no-command _ _ _) = 0

reached : Taken → So-far
reached (_ for _ then x)    = reached x
reached (_ to _ again x)    = reached x
reached (no-more-rows s _) = s
reached (no-grant s _ _)   = s
reached (no-command s _ _) = s

-- The same pages as CA32O's reader would show them for the list of the realised grants
as-listed : Taken → Listed.Taken
as-listed (vs for _ then x)    = vs Listed.then as-listed x
as-listed (_ to _ again x)    = as-listed x
as-listed (no-more-rows s _) = Listed.no-more-rows s []
as-listed (no-grant s _ _)   = Listed.used-up s
as-listed (no-command s _ _) = Listed.used-up s

-- Where a reader is. That no row is left and that the search has ended are two things.
data Standing : Set where
  rows-left  : Status → Standing
  none-yet   : Standing        -- all rows under this fuel, and the search was cut: more fuel may give more
  none-ever  : Standing        -- all rows that there are

standing : So-far → Standing
standing (so-far _ _ true  e)         = rows-left e
standing (so-far _ _ false cut)       = none-yet
standing (so-far _ _ false exhausted) = none-ever

------------------------------------------------------------------------
-- Some policies

-- The number of rows in a page's own question
asked-in : Page → Nat
asked-in (page (asks _ _ _ _ _ _ most) _ _ _ _) = most

-- One row first, and then twice as many each time. After a refusal it stops.
doubling : Policy
doubling (passed g)      = by (asked-in g)
  where
  by : Nat → Nat
  by zero    = 1
  by (suc n) = suc n + suc n
doubling (refused _ _ _) = 0

half : Nat → Nat
half zero          = 0
half (suc zero)    = 0
half (suc (suc n)) = suc (half n)

-- n rows each time. If a page is short although there are more rows, half as many, from there on. That is
-- how one finds out what someone gives at most. After any other refusal it stops.
halving : Nat → Policy
halving n (passed g)              = by (asked-in g)
  where
  by : Nat → Nat
  by zero      = n
  by m@(suc _) = m
halving n (refused too-short m _) = half m
halving n (refused _ _ _)         = 0

-- Never takes no for an answer.
insisting : Nat → Policy
insisting n _ = suc n
