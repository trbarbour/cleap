{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, what computes: CA37S's client, with CA36H's test of the whole ledger carried from look to look. The client, its queues, its pace and what it
-- publishes are CA37S's. But CA37S tests all pairs, triples and groups of four neighbours again at each look. Here a look reads only what was still open at the
-- look before it.
--   What is carried belongs to no region and to no question. An answer, an empty pair, a split and another next question leave it as it is. So
-- nothing has to be done for it between two looks, and it may come from any earlier look.
--   As in CA36H, a look may stop at the first thing that is still open (`glance`) or go through all of it (`sweep`). If the client's own limits meet, nothing is read.
module CA38L.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known ; Asked)
open import CA36H.Carried using (Carried ; How ; looked ; untouched ; number-of ; closed-with)
open import CA37D.Turns using (Policy)
open import CA37H.Paced using (Force ; Pace)
open import CA37S.Client public using (module Queueing)
open import CA37S.Queues using (by-queues ; sum-of)

private variable
  n : Nat

module Carrying (force : Force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Queueing force which policy last meet number xs ns steps period public

  -- The test, one look further
  carry : How → State → Carried n → Carried n
  carry how s c = choose (meets (best (client s))) c (looked ns (its-ledger s) how c)

  -- The client's own limits, and what the test makes of them
  whole-limits : State → Carried n → Limits
  whole-limits s c = by (best (client s))
    where
    by : Limits → Limits
    by k = choose (meets k) k (closed-with (number-of c) k)

  -- What a look reads: these, and the limits of the queues
  reading-of : Queued → Carried n → Limits
  reading-of (queued s ws) c = by-queues ws (whole-limits s c)

  -- A reading with no test of the whole ledger: the client's own limits and the sum of the queues, also if there is only one. CA38L.Simpler says what is known of it.
  sum-limits : Queued → Limits
  sum-limits (queued s ws) = by (best (client s))
    where
    by : Limits → Limits
    by k = choose (meets k) k (narrower k (sum-of ws))

  data Carrying : Set where
    carrying : Publishing → Carried n → Carrying

  without-it : Carrying → Publishing
  without-it (carrying x _) = x

  what-is-carried : Carrying → Carried n
  what-is-carried (carrying _ c) = c

  -- `cut`: what this reading makes of everything that was published before
  seen : (cut : Limits → Limits) → How → Carried n → Running → Carrying
  seen cut how c r@(running _ w@(queued s _) _) = with-carried (carry how s c)
    where
    with-carried : Carried n → Carrying
    with-carried c = carrying (publishing r (cut (reading-of w c))) c

  -- The first look is before any solve.
  begin-carrying : How → Pace → Hints n → (budget : Nat) → Carrying
  begin-carrying how p zs b = seen (λ k → k) how (untouched ns) (running p (begin-queued zs b) 0)

  -- One more part of the credit, and then a look
  grant : Nat × How → Carrying → Carrying
  grant (a , how) (carrying (publishing (running p w left) k) c) = seen (narrower k) how c (run (left + a) p w)

  grants : List (Nat × How) → Carrying → Carrying
  grants []       x = x
  grants (g ∷ gs) x = grants gs (grant g x)
