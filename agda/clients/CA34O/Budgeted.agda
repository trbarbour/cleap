{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34O, what computes: CA33O's reader with three budgets instead of one.
--
--   commands   one for each question, whatever comes of it;
--   rows       for the pages that pass: what was asked for, also if a last page is shorter. No question asks
--              for more than is left of them, so a grant that is too large is cut;
--   refusals   one for each page that is refused. Before a question one has to be left, since every page can
--              be refused.
--
-- So neither the pages that pass nor those that are refused use up what is for the others. A refused page
-- never had more rows than all for which there is a budget, and that limits the work on them, too.
--
-- The policy sees all three before each choice, beside CA33O's last reply. How long it computes isn't
-- counted, but only how often it is asked: once for each command, and at most once more.
module CA34O.Budgeted where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA21D.Checking using (smaller)
open import CA29O.Page
open import CA31O.Sequence
open import CA33O.Adaptive as Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer)

record Budget : Set where
  constructor budget
  field
    commands rows refusals : Nat

Policy : Set
Policy = Budget → Last → Nat

data Taken : Set where
  _for_then_     : List Row → (grant : Nat) → Taken → Taken        -- the rows of a page that passed
  _to_again_     : Refusal → (grant : Nat) → Taken → Taken         -- a page was refused, and all is as before
  no-more-rows   : So-far → Budget → Taken                         -- under this fuel. The status is in it
  no-grant       : So-far → Budget → Last → Taken                  -- the policy gave 0
  no-command     : So-far → Budget → (wanted : Nat) → Last → Taken  -- the policy would go on in these three
  no-refusal     : So-far → Budget → (wanted : Nat) → Last → Taken
  no-row         : So-far → Budget → (wanted : Nat) → Last → Taken

module _ (policy : Policy) (answer : Answerer) where

  run      : (k R F : Nat) → Last → So-far → Taken
  run-if   : (more : Bool) → (k R F : Nat) → Last → So-far → Taken
  run-by   : (wanted : Nat) → (k R F : Nat) → Last → So-far → Taken
  -- One is taken from each. The question is for n + 1 rows, and `rest` are left if it passes.
  ask      : (n k R F : Nat) → Last → So-far → Taken
  run-with : Maybe Refusal → (n k R F : Nat) → Last → So-far → Page → Taken
  run k R F l s@(so-far _ _ more _) = run-if more k R F l s
  run-if false k R F l s = no-more-rows s (budget k R F)
  run-if true  k R F l s = run-by (policy (budget k R F) l) k R F l s
  run-by zero    k       R       F       l s = no-grant s (budget k R F) l
  run-by (suc n) zero    R       F       l s = no-command s (budget 0 R F) (suc n) l
  run-by (suc n) (suc k) R       zero    l s = no-refusal s (budget (suc k) R 0) (suc n) l
  run-by (suc n) (suc k) zero    (suc F) l s = no-row s (budget (suc k) 0 (suc F)) (suc n) l
  run-by (suc n) (suc k) (suc R) (suc F) l s = ask (smaller n R) k R F l s
  ask n k R F l s = check (answer k (next-question s (suc n)))
    where
    check : Page → Taken
    check h = run-with (verdict (next-question s (suc n)) h) n k R F l s h
  run-with (just r) n k R F l s h = r to suc n again run k (suc R) F (refused r (suc n) (page-in-last l)) s
  run-with nothing  n k R F l s h = rows-of h for suc n then run k (R - n) (suc F) (passed h) (further s (suc n) h)

-- For one fuel, as in CA33O. The first page has length 0, and is checked. It takes from no budget.
data Begun : Set where
  begun     : Taken → Begun
  not-begun : Refusal → Begun

from-zero : Policy → Answerer → (p t b c fuel start : Nat) → Budget → Begun
begun-if  : Policy → Answerer → Maybe Refusal → Budget → Page → Begun
from-zero policy answer p t b c fuel start (budget k R F) = with-first (answer k (asks p t b c fuel start 0))
  where
  with-first : Page → Begun
  with-first g = begun-if policy answer (verdict (asks p t b c fuel start 0) g) (budget k R F) g
begun-if policy answer nothing  (budget k R F) g = begun (run policy answer k R F (passed g) (without-rows g))
begun-if policy answer (just r) b              g = not-begun r

------------------------------------------------------------------------
-- What a transcript says

-- Without the budgets of rows and refusals it is one of CA33O's.
forget : Taken → Adaptive.Taken
forget (vs for n then x)       = vs Adaptive.for n then forget x
forget (r to n again x)        = r Adaptive.to n again forget x
forget (no-more-rows s b)      = Adaptive.no-more-rows s (Budget.commands b)
forget (no-grant s b l)        = Adaptive.no-grant s (Budget.commands b) l
forget (no-command s _ n l)    = Adaptive.no-command s n l
forget (no-refusal s _ n l)    = Adaptive.no-command s n l
forget (no-row s _ n l)        = Adaptive.no-command s n l

given : Taken → List Row
given x = Adaptive.given (forget x)

-- The grants of the pages that passed, as they were cut
realised : Taken → List Nat
realised x = Adaptive.realised (forget x)

refusals : Taken → Nat
refusals x = Adaptive.refusals (forget x)

reached : Taken → So-far
reached x = Adaptive.reached (forget x)

-- The rows that were given out by the first j steps, passed or refused, and what was granted for them
rows-in : (j : Nat) → Taken → List Row
rows-in (suc j) (vs for _ then x) = vs ++ rows-in j x
rows-in (suc j) (_ to _ again x)  = rows-in j x
rows-in _       _                 = []

granted-in : (j : Nat) → Taken → Nat
granted-in (suc j) (_ for n then x) = n + granted-in j x
granted-in (suc j) (_ to _ again x) = granted-in j x
granted-in _       _                = 0

-- All rows that refused pages were asked for
rejected : Taken → Nat
rejected (_ for _ then x)       = rejected x
rejected (_ to n again x)       = n + rejected x
rejected (no-more-rows _ _)     = 0
rejected (no-grant _ _ _)       = 0
rejected (no-command _ _ _ _)   = 0
rejected (no-refusal _ _ _ _)   = 0
rejected (no-row _ _ _ _)       = 0

unspent : Taken → Budget
unspent (_ for _ then x)       = unspent x
unspent (_ to _ again x)       = unspent x
unspent (no-more-rows _ b)     = b
unspent (no-grant _ b _)       = b
unspent (no-command _ b _ _)   = b
unspent (no-refusal _ b _ _)   = b
unspent (no-row _ b _ _)       = b

------------------------------------------------------------------------
-- Some policies

-- One of CA33O, which doesn't look at the budgets
blind : Adaptive.Policy → Policy
blind f _ = f

-- All rows that are left, at once. After a refusal it asks for one row, and then for all again.
all-at-once : Policy
all-at-once (budget _ R _) (passed _)      = R
all-at-once (budget _ _ _) (refused _ _ _) = 1

-- After a refusal it asks again only if one more could be paid for.
careful : Policy
careful _                          (passed _)      = 1
careful (budget _ _ zero)          (refused _ _ _) = 0
careful (budget _ _ (suc zero))    (refused _ _ _) = 0
careful (budget _ _ (suc (suc _))) (refused _ _ _) = 1
