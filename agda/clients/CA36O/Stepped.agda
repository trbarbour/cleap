{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36O, what computes: CA35O's reader with a program as its policy, and a fifth limit, on the steps that
-- the program takes in all its calls together.
--
-- The program is called wherever CA35O's reader asks its policy: whenever rows are left. That is also so if no
-- command is left. Then its last call is paid like any other, and it can't lead to a page. Steps don't come
-- back, whatever becomes of the page.
--
-- If the steps run out in a call, the reader ends as `undecided`. No command, row, refusal or look is taken for
-- that call, and nobody is asked. This is no end of CA35O's: those say what the policy wanted.
module CA36O.Stepped where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA21D.Checking using (smaller)
open import CA29O.Page
open import CA31O.Sequence
open import CA33O.Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer)
open import CA34O.Budgeted using (Budget ; budget)
open import CA35O.Meter
open import CA35O.Metered as Before using (Why ; no-more-rows ; no-grant ; no-command ; no-refusal ; no-row ; no-work ; unfinished)
open import CA36O.Language using (Program ; Called ; decided ; undecided ; call)

-- What one call took
record Took : Set where
  constructor took
  field
    steps compared : Nat

data Taken : Set where
  _for_after_then_         : List Row → (grant : Nat) → Took → Taken → Taken
  _to_looks_after_again_   : Refusal → (grant looks : Nat) → Took → Taken → Taken
  -- With the last call, if there was one for this end, and with the steps that are left
  stops                    : Why → So-far → Budget → (work : Nat) → Last → Maybe Took → (steps : Nat) → Taken
  -- With all steps that were left before this call, and the comparisons among them
  undecided-after_at       : Took → So-far → Budget → (work : Nat) → Last → Taken

module _ (program : Program) (answer : Answerer) where

  run      : (k R F W S : Nat) → Last → So-far → Taken
  run-if   : (more : Bool) → (k R F W S : Nat) → Last → So-far → Taken
  run-with : Called → (k R F W S : Nat) → Last → So-far → Taken
  run-by   : (wanted : Nat) → Took → (k R F W S : Nat) → Last → So-far → Taken
  ask      : (n : Nat) → Took → (k R F W S : Nat) → Last → So-far → Taken
  checked  : Checked → (n : Nat) → Took → (k R F W S : Nat) → Last → So-far → Page → Taken
  run k R F W S l s@(so-far _ _ more _) = run-if more k R F W S l s
  run-if false k R F W S l s = stops no-more-rows s (budget k R F) W l nothing S
  run-if true  k R F W S l s = run-with (call program (budget k R F) W l S) k R F W S l s
  run-with (undecided c)   k R F W S l s = undecided-after (took S c) at s (budget k R F) W l
  run-with (decided n T c) k R F W S l s = run-by n (took (S - T) c) k R F W T l s
  run-by zero    u k       R       F       W       S l s = stops no-grant s (budget k R F) W l (just u) S
  run-by (suc n) u zero    R       F       W       S l s = stops (no-command (suc n)) s (budget 0 R F) W l (just u) S
  run-by (suc n) u (suc k) R       zero    W       S l s = stops (no-refusal (suc n)) s (budget (suc k) R 0) W l (just u) S
  run-by (suc n) u (suc k) zero    (suc F) W       S l s = stops (no-row (suc n)) s (budget (suc k) 0 (suc F)) W l (just u) S
  run-by (suc n) u (suc k) (suc R) (suc F) zero    S l s = stops (no-work (suc n)) s (budget (suc k) (suc R) (suc F)) 0 l (just u) S
  run-by (suc n) u (suc k) (suc R) (suc F) (suc W) S l s = ask (smaller n R) u k R F (suc W) S l s
  ask n u k R F W S l s = check (answer k (next-question s (suc n)))
    where
    check : Page → Taken
    check h = checked (metered W (next-question s (suc n)) h) n u k R F W S l s h
  checked ran-out               n u k R F W S l s h = stops (unfinished (suc n) W) s (budget k (suc R) (suc F)) 0 l (just u) S
  checked (finished (just r) V) n u k R F W S l s h = r to suc n looks (W - V) after u again run k (suc R) F V S (refused r (suc n) (page-in-last l)) s
  checked (finished nothing V)  n u k R F W S l s h = rows-of h for suc n after u then run k (R - n) (suc F) W S (passed h) (further s (suc n) h)

-- As in CA35O, the page of length 0 at the start is checked first. No policy is asked for it.
data Begun : Set where
  begun       : Taken → Begun
  not-begun   : Refusal → Begun
  not-checked : Begun

from-zero : Program → Answerer → (p t b c fuel start : Nat) → Budget → (work steps : Nat) → Begun
from-zero program answer p t b c fuel start (budget k R F) W S = with-first (answer k (asks p t b c fuel start 0))
  where
  begun-if : Checked → Page → Begun
  begun-if (finished nothing _)  g = begun (run program answer k R F W S (passed g) (without-rows g))
  begun-if (finished (just r) _) g = not-begun r
  begun-if ran-out               g = not-checked
  with-first : Page → Begun
  with-first g = begun-if (metered W (asks p t b c fuel start 0) g) g

------------------------------------------------------------------------
-- What a transcript says

given : Taken → List Row
given (vs for _ after _ then x)        = vs ++ given x
given (_ to _ looks _ after _ again x) = given x
given _                                = []

pages : Taken → Nat
pages (_ for _ after _ then x)        = suc (pages x)
pages (_ to _ looks _ after _ again x) = suc (pages x)
pages _                                = 0

took-steps : Maybe Took → Nat
took-steps (just (took n _)) = n
took-steps nothing           = 0

-- All steps, and the comparisons among them
steps-in compared-in : Taken → Nat
steps-in (_ for _ after took n _ then x)        = n + steps-in x
steps-in (_ to _ looks _ after took n _ again x) = n + steps-in x
steps-in (stops _ _ _ _ _ u _)                  = took-steps u
steps-in (undecided-after took n _ at _ _ _ _)  = n
compared-in (_ for _ after took _ c then x)        = c + compared-in x
compared-in (_ to _ looks _ after took _ c again x) = c + compared-in x
compared-in (stops _ _ _ _ _ (just (took _ c)) _)  = c
compared-in (stops _ _ _ _ _ nothing _)            = 0
compared-in (undecided-after took _ c at _ _ _ _)  = c

steps-left : Taken → Nat
steps-left (_ for _ after _ then x)         = steps-left x
steps-left (_ to _ looks _ after _ again x) = steps-left x
steps-left (stops _ _ _ _ _ _ s)            = s
steps-left (undecided-after _ at _ _ _ _)   = 0

unspent : Taken → Budget
unspent (_ for _ after _ then x)         = unspent x
unspent (_ to _ looks _ after _ again x) = unspent x
unspent (stops _ _ b _ _ _ _)            = b
unspent (undecided-after _ at _ b _ _)   = b

-- The calls of the program, and those that led to no command: at most the last one
calls : Taken → Nat
calls (_ for _ after _ then x)         = suc (calls x)
calls (_ to _ looks _ after _ again x) = suc (calls x)
calls (stops _ _ _ _ _ (just _) _)     = 1
calls (stops _ _ _ _ _ nothing _)      = 0
calls (undecided-after _ at _ _ _ _)   = 1

in-vain : Taken → Nat
in-vain (_ for _ after _ then x)                  = in-vain x
in-vain (_ to _ looks _ after _ again x)          = in-vain x
in-vain (stops (unfinished _ _) _ _ _ _ _ _)      = 0
in-vain (stops _ _ _ _ _ (just _) _)              = 1
in-vain (stops _ _ _ _ _ nothing _)               = 0
in-vain (undecided-after _ at _ _ _ _)            = 1

is-undecided : Taken → Bool
is-undecided (_ for _ after _ then x)         = is-undecided x
is-undecided (_ to _ looks _ after _ again x) = is-undecided x
is-undecided (stops _ _ _ _ _ _ _)            = false
is-undecided (undecided-after _ at _ _ _ _)   = true

-- The same as a transcript of CA35O. Where the steps ran out, its reader goes on with the policy f.
resumed : Before.Policy → Answerer → Taken → Before.Taken
resumed f answer (vs for n after _ then x)         = vs Before.for n then resumed f answer x
resumed f answer (r to n looks c after _ again x)  = r Before.to n looks c again resumed f answer x
resumed f answer (stops y s b w l _ _)             = Before.stops y s b w l
resumed f answer (undecided-after _ at s (budget k R F) w l) = Before.run f answer k R F w l s
