{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, what computes: CA36O's reader with a sixth limit, on the size of the numbers in its program.
--
-- There is one more end, `too-large-after`. It is neither a grant of 0 nor `undecided`: more steps wouldn't
-- help. The steps up to the operation that was refused are paid, that one included, and the others are left.
-- As with `undecided-after`, nothing else is taken for that call, and nobody is asked.
module CA37O.Reader where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA21D.Checking using (smaller)
open import CA29O.Page
open import CA31O.Sequence
open import CA33O.Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer)
open import CA34O.Budgeted using (Budget ; budget)
open import CA35O.Meter
open import CA35O.Metered using (Why ; no-more-rows ; no-grant ; no-command ; no-refusal ; no-row ; no-work ; unfinished)
open import CA36O.Language using (Program)
import CA36O.Stepped as Before
open import CA37O.Bounded

-- What one call took
record Took : Set where
  constructor took
  field
    steps : Nat
    work  : Worked

data Taken : Set where
  _for_after_then_          : List Row → (grant : Nat) → Took → Taken → Taken
  _to_looks_after_again_    : Refusal → (grant looks : Nat) → Took → Taken → Taken
  stops                     : Why → So-far → Budget → (work : Nat) → Last → Maybe Took → (steps : Nat) → Taken
  undecided-after_at        : Took → So-far → Budget → (work : Nat) → Last → Taken
  too-large-after_at        : Took → So-far → Budget → (work : Nat) → Last → (steps : Nat) → Taken

module _ (M : Nat) (program : Program) (answer : Answerer) where

  run      : (k R F W S : Nat) → Last → So-far → Taken
  run-if   : (more : Bool) → (k R F W S : Nat) → Last → So-far → Taken
  run-with : Called → (k R F W S : Nat) → Last → So-far → Taken
  run-by   : (wanted : Nat) → Took → (k R F W S : Nat) → Last → So-far → Taken
  ask      : (n : Nat) → Took → (k R F W S : Nat) → Last → So-far → Taken
  checked  : Checked → (n : Nat) → Took → (k R F W S : Nat) → Last → So-far → Page → Taken
  run k R F W S l s@(so-far _ _ more _) = run-if more k R F W S l s
  run-if false k R F W S l s = stops no-more-rows s (budget k R F) W l nothing S
  run-if true  k R F W S l s = run-with (call M program (budget k R F) W l S) k R F W S l s
  run-with (undecided c)   k R F W S l s = undecided-after (took S c) at s (budget k R F) W l
  run-with (too-large T c) k R F W S l s = too-large-after (took (S - T) c) at s (budget k R F) W l T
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

-- As in CA36O, the page of length 0 at the start is checked first, without a call.
data Begun : Set where
  begun       : Taken → Begun
  not-begun   : Refusal → Begun
  not-checked : Begun

from-zero : (M : Nat) → Program → Answerer → (p t b c fuel start : Nat) → Budget → (work steps : Nat) → Begun
from-zero M program answer p t b c fuel start (budget k R F) W S = with-first (answer k (asks p t b c fuel start 0))
  where
  begun-if : Checked → Page → Begun
  begun-if (finished nothing _)  g = begun (run M program answer k R F W S (passed g) (without-rows g))
  begun-if (finished (just r) _) g = not-begun r
  begun-if ran-out               g = not-checked
  with-first : Page → Begun
  with-first g = begun-if (metered W (asks p t b c fuel start 0) g) g

------------------------------------------------------------------------
-- What a transcript says

given : Taken → List Row
given (vs for _ after _ then x)         = vs ++ given x
given (_ to _ looks _ after _ again x)  = given x
given _                                 = []

pages : Taken → Nat
pages (_ for _ after _ then x)         = suc (pages x)
pages (_ to _ looks _ after _ again x) = suc (pages x)
pages _                                = 0

-- The grants of its pages
granted-in : Taken → Nat
granted-in (_ for n after _ then x)         = n + granted-in x
granted-in (_ to _ looks _ after _ again x) = granted-in x
granted-in _                                = 0

both : Worked → Nat
both (worked c a) = c + a

-- All steps, and all operations on numbers
steps-in work-in : Taken → Nat
steps-in (_ for _ after took n _ then x)          = n + steps-in x
steps-in (_ to _ looks _ after took n _ again x)  = n + steps-in x
steps-in (stops _ _ _ _ _ (just (took n _)) _)    = n
steps-in (stops _ _ _ _ _ nothing _)              = 0
steps-in (undecided-after took n _ at _ _ _ _)    = n
steps-in (too-large-after took n _ at _ _ _ _ _)  = n
work-in (_ for _ after took _ c then x)           = both c + work-in x
work-in (_ to _ looks _ after took _ c again x)   = both c + work-in x
work-in (stops _ _ _ _ _ (just (took _ c)) _)     = both c
work-in (stops _ _ _ _ _ nothing _)               = 0
work-in (undecided-after took _ c at _ _ _ _)     = both c
work-in (too-large-after took _ c at _ _ _ _ _)   = both c

steps-left-in : Taken → Nat
steps-left-in (_ for _ after _ then x)         = steps-left-in x
steps-left-in (_ to _ looks _ after _ again x) = steps-left-in x
steps-left-in (stops _ _ _ _ _ _ S)            = S
steps-left-in (undecided-after _ at _ _ _ _)   = 0
steps-left-in (too-large-after _ at _ _ _ _ S) = S

was-too-large : Taken → Bool
was-too-large (_ for _ after _ then x)         = was-too-large x
was-too-large (_ to _ looks _ after _ again x) = was-too-large x
was-too-large (too-large-after _ at _ _ _ _ _) = true
was-too-large _                                = false

-- Transcripts of CA36O without its count of comparisons, which is another one
bare : Before.Took → Before.Took
bare (Before.took n _) = Before.took n 0

bare-call : Maybe Before.Took → Maybe Before.Took
bare-call (just u) = just (bare u)
bare-call nothing  = nothing

plain : Before.Taken → Before.Taken
plain (vs Before.for n after u then x)          = vs Before.for n after bare u then plain x
plain (r Before.to n looks c after u again x)   = r Before.to n looks c after bare u again plain x
plain (Before.stops y s b w l u S)              = Before.stops y s b w l (bare-call u) S
plain (Before.undecided-after u at s b w l)     = Before.undecided-after bare u at s b w l

-- The same as a transcript of CA36O. Where a number was too large its reader goes on, with the steps that were
-- there before that call.
module _ (program : Program) (answer : Answerer) where
  resumed : Taken → Before.Taken
  resumed (vs for n after took t _ then x)                        = vs Before.for n after Before.took t 0 then resumed x
  resumed (r to n looks c after took t _ again x)                 = r Before.to n looks c after Before.took t 0 again resumed x
  resumed (stops y s b w l (just (took t _)) S)                   = Before.stops y s b w l (just (Before.took t 0)) S
  resumed (stops y s b w l nothing S)                             = Before.stops y s b w l nothing S
  resumed (undecided-after took t _ at s b w l)                   = Before.undecided-after Before.took t 0 at s b w l
  resumed (too-large-after took t _ at s (budget k R F) w l S)    = plain (Before.run program answer k R F w (t + S) l s)
