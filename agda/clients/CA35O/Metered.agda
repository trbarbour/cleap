{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35O, what computes: CA34O's reader with a fourth limit, on the work of checking pages that are
-- refused.
--
-- A page that comes is checked with all the work that is left. If it passes, its payment comes back: its
-- looks are limited by its grant, which the budget of rows has paid. If it is refused, the payment is gone.
-- If the work runs out in the middle of a page, nothing is known of that page and none of its rows is given
-- out. The command for it is used, and rows and refusals are as before. The reader ends there, since
-- without work no page can pass. For the same reason nothing is asked if no work is left.
--
-- All ends have one constructor, with the reason, the state, and what is left of all four.
module CA35O.Metered where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA21D.Checking using (smaller)
open import CA29O.Page
open import CA31O.Sequence
open import CA33O.Adaptive as Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer)
open import CA34O.Budgeted as Budgeted using (Budget ; budget)
open import CA35O.Meter

Policy : Set
Policy = Budget → (work : Nat) → Last → Nat

data Why : Set where
  no-more-rows : Why                          -- under this fuel. The status is in the state
  no-grant     : Why                          -- the policy gave 0
  no-command no-refusal no-row no-work : (wanted : Nat) → Why      -- the policy would go on, and nobody is asked
  unfinished   : (wanted looks : Nat) → Why   -- the page came, and its check needs more than these looks

data Taken : Set where
  _for_then_         : List Row → (grant : Nat) → Taken → Taken                       -- as in CA34O
  _to_looks_again_   : Refusal → (grant looks : Nat) → Taken → Taken                  -- with the work that is gone
  stops              : Why → So-far → Budget → (work : Nat) → Last → Taken

module _ (policy : Policy) (answer : Answerer) where

  run      : (k R F W : Nat) → Last → So-far → Taken
  run-if   : (more : Bool) → (k R F W : Nat) → Last → So-far → Taken
  run-by   : (wanted : Nat) → (k R F W : Nat) → Last → So-far → Taken
  -- One is taken from each but the work, for n + 1 rows.
  ask      : (n k R F W : Nat) → Last → So-far → Taken
  run-with : Checked → (n k R F W : Nat) → Last → So-far → Page → Taken
  run k R F W l s@(so-far _ _ more _) = run-if more k R F W l s
  run-if false k R F W l s = stops no-more-rows s (budget k R F) W l
  run-if true  k R F W l s = run-by (policy (budget k R F) W l) k R F W l s
  run-by zero    k       R       F       W       l s = stops no-grant s (budget k R F) W l
  run-by (suc n) zero    R       F       W       l s = stops (no-command (suc n)) s (budget 0 R F) W l
  run-by (suc n) (suc k) R       zero    W       l s = stops (no-refusal (suc n)) s (budget (suc k) R 0) W l
  run-by (suc n) (suc k) zero    (suc F) W       l s = stops (no-row (suc n)) s (budget (suc k) 0 (suc F)) W l
  run-by (suc n) (suc k) (suc R) (suc F) zero    l s = stops (no-work (suc n)) s (budget (suc k) (suc R) (suc F)) 0 l
  run-by (suc n) (suc k) (suc R) (suc F) (suc W) l s = ask (smaller n R) k R F (suc W) l s
  ask n k R F W l s = check (answer k (next-question s (suc n)))
    where
    check : Page → Taken
    check h = run-with (metered W (next-question s (suc n)) h) n k R F W l s h
  run-with ran-out               n k R F W l s h = stops (unfinished (suc n) W) s (budget k (suc R) (suc F)) 0 l
  run-with (finished (just r) V) n k R F W l s h = r to suc n looks (W - V) again run k (suc R) F V (refused r (suc n) (page-in-last l)) s
  run-with (finished nothing V)  n k R F W l s h = rows-of h for suc n then run k (R - n) (suc F) W (passed h) (further s (suc n) h)

-- The page of length 0 at the start is checked with the same limit. It has two looks if it is right.
data Begun : Set where
  begun       : Taken → Begun
  not-begun   : Refusal → Begun
  not-checked : Begun

from-zero : Policy → Answerer → (p t b c fuel start : Nat) → Budget → (work : Nat) → Begun
begun-if  : Policy → Answerer → Checked → Budget → (work : Nat) → Page → Begun
from-zero policy answer p t b c fuel start (budget k R F) W = with-first (answer k (asks p t b c fuel start 0))
  where
  with-first : Page → Begun
  with-first g = begun-if policy answer (metered W (asks p t b c fuel start 0) g) (budget k R F) W g
begun-if policy answer (finished nothing _)  (budget k R F) W g = begun (run policy answer k R F W (passed g) (without-rows g))
begun-if policy answer (finished (just r) _) b              W g = not-begun r
begun-if policy answer ran-out               b              W g = not-checked

------------------------------------------------------------------------
-- What a transcript says

given : Taken → List Row
given (vs for _ then x)         = vs ++ given x
given (_ to _ looks _ again x)  = given x
given (stops _ _ _ _ _)         = []

-- The grants of the pages that passed, as they were cut
realised : Taken → List Nat
realised (_ for n then x)         = n ∷ realised x
realised (_ to _ looks _ again x) = realised x
realised (stops _ _ _ _ _)        = []

refusals : Taken → Nat
refusals (_ for _ then x)         = refusals x
refusals (_ to _ looks _ again x) = suc (refusals x)
refusals (stops _ _ _ _ _)        = 0

-- All rows that refused pages were asked for
rejected : Taken → Nat
rejected (_ for _ then x)         = rejected x
rejected (_ to n looks _ again x) = n + rejected x
rejected (stops _ _ _ _ _)        = 0

-- The page whose check isn't finished: the question for it, and the looks at it
halves : Why → Nat
halves (unfinished _ _) = 1
halves _                = 0
looks-of : Why → Nat
looks-of (unfinished _ w) = w
looks-of _                = 0

half-done : Taken → Nat
half-done (_ for _ then x)         = half-done x
half-done (_ to _ looks _ again x) = half-done x
half-done (stops w _ _ _ _)        = halves w

-- The looks at refused pages, and at the one that isn't finished
in-vain : Taken → Nat
in-vain (_ for _ then x)         = in-vain x
in-vain (_ to _ looks w again x) = w + in-vain x
in-vain (stops why _ _ _ _)      = looks-of why

reached : Taken → So-far
reached (_ for _ then x)         = reached x
reached (_ to _ looks _ again x) = reached x
reached (stops _ s _ _ _)        = s

unspent : Taken → Budget
unspent (_ for _ then x)         = unspent x
unspent (_ to _ looks _ again x) = unspent x
unspent (stops _ _ b _ _)        = b

work-left : Taken → Nat
work-left (_ for _ then x)         = work-left x
work-left (_ to _ looks _ again x) = work-left x
work-left (stops _ _ _ w _)        = w

-- The rows that were given out by the first j steps, and what was granted for them
rows-in : (j : Nat) → Taken → List Row
rows-in (suc j) (vs for _ then x)        = vs ++ rows-in j x
rows-in (suc j) (_ to _ looks _ again x) = rows-in j x
rows-in _       _                        = []

granted-in : (j : Nat) → Taken → Nat
granted-in (suc j) (_ for n then x)         = n + granted-in j x
granted-in (suc j) (_ to _ looks _ again x) = granted-in j x
granted-in _       _                        = 0

-- The transcript goes on with CA34O's reader from there. The command of a page whose check wasn't finished is
-- given again, and the page is asked for again.
resumed : Budgeted.Policy → Answerer → Taken → Budgeted.Taken
resumed f answer (vs for n then x)          = vs Budgeted.for n then resumed f answer x
resumed f answer (r to n looks _ again x)   = r Budgeted.to n again resumed f answer x
resumed f answer (stops y s b@(budget k R F) w l) = by y
  where
  by : Why → Budgeted.Taken
  by no-more-rows     = Budgeted.no-more-rows s b
  by no-grant         = Budgeted.no-grant s b l
  by (no-command n)   = Budgeted.no-command s b n l
  by (no-refusal n)   = Budgeted.no-refusal s b n l
  by (no-row n)       = Budgeted.no-row s b n l
  by (no-work n)      = Budgeted.run-by f answer n k R F l s
  by (unfinished n _) = Budgeted.run-by f answer n (suc k) R F l s

------------------------------------------------------------------------
-- Some policies

-- One of CA34O, which doesn't look at the work
blind : Budgeted.Policy → Policy
blind f b _ = f b

-- It asks for no more than what can be checked with the work that is left, whatever comes. So no check stops
-- in the middle. With fewer than three units it stops.
affordable : Policy → Policy
affordable f b w l = smaller (f b w l) (w - 2)
