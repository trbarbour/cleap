{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, what computes, second part: CA37D's client with the queues beside it. It pays one solve at a time. Where CA37D asks its certificate for all regions, it
-- takes the next question from the queues.
--   A caller looks when they want. What they get is published: it is cut with everything that was published before, so it never gets wider.
--   CA37H's pace says after how many solves the queues are brought up to date if nobody looks. Only who is in which queue is settled then.
module CA37S.Client where

open import Kics.Base
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known ; Asked ; question)
open import CA35S.Probes using (module Probing)
open import CA37D.Client using (module Regional)
open import CA37D.Turns using (Policy ; Turns ; places)
open import CA37H.Paced using (Pace ; waiting ; passing ; longer ; Force ; Done ; spine) renaming (done to all-done)
open import CA37S.Queues

private variable
  n : Nat

module Settling (force : Force) where

  queues-done : List (Queue n) → Done
  queues-done []                 = all-done
  queues-done (queue g _ _ ∷ ws) = force (spine g) λ _ → queues-done ws

module Queueing (force : Force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Regional which policy last meet number xs ns steps period public
  open Settling force

  data Queued : Set where
    queued : State → List (Queue n) → Queued

  its-state : Queued → State
  its-state (queued s _) = s

  its-queues : Queued → List (Queue n)
  its-queues (queued _ ws) = ws

  its-known : State → Known n
  its-known s = ledger-of (client s)

  begin-queued : Hints n → (budget : Nat) → Queued
  begin-queued zs b = with-queues (opening zs b)
    where
    with-queues : State → Queued
    with-queues s = queued s (all-queues which ns (its-known s) (places (place s)))

  ----------------------------------------------------------------------
  -- 1. One solve

  -- CA37D's `spend 1`, with the question from the queues
  probe-with : (t : Known n) → Limits → Turns n → (budget probed : Nat) → List (Asked n) → Chosen n → State × Nat
  probe-with t k p b l ps nobody      = state (done t k) p (suc b) l ps , 1
  probe-with t k p b l ps (this q p′) = state (with-ledger (keep t q) (done t k)) p′ b (suc l) (q ∷ ps) , 0

  one-probe : (t : Known n) → Limits → Turns n → (budget probed : Nat) → List (Asked n) → List (Queue n) → Bool → State × Nat
  one-probe t k p b       l ps ws true  = state (done t k) p b l ps , 1
  one-probe t k p zero    l ps ws false = state (done t k) p zero l ps , 1
  one-probe t k p (suc b) l ps ws false = probe-with t k p b l ps (chosen policy ns t p ws)

  one : State → List (Queue n) → State × Nat
  one s@(state (waiting _ _ _ _ _ _ _ _) _ _ _ _) ws = spend 1 s
  one (state (done t k) p b l ps)              ws = one-probe t k p b l ps ws (meets k)

  newest : (old new : State) → List (Asked n) → List (Queue n) → List (Queue n)
  newest old new []      ws = ws
  newest old new (q ∷ _) ws = after-answer which ns (its-known old) (its-known new) (places (place new)) (question q) ws

  ----------------------------------------------------------------------
  -- 2. Many solves, at a pace

  settled : {B : Set} → Queued → (Queued → B) → B
  settled w@(queued _ ws) k = force (queues-done ws) λ _ → k w

  turn : {B : Set} → Pace → Queued → (Pace → Queued → B) → B
  turn waiting               w k = k waiting w
  turn (passing (suc m) i d) w k = k (passing m i d) w
  turn (passing zero    i d) w k = settled w (k (passing (longer d i) (longer d i) d))

  -- And how much of the credit is left
  data Running : Set where
    running : Pace → Queued → (left : Nat) → Running

  without-pace : Running → Queued × Nat
  without-pace (running _ w left) = w , left

  mutual

    run : Nat → Pace → Queued → Running
    run zero    p w                = running p w zero
    run (suc a) p (queued s ws) = behind a p s ws (one s ws)

    behind : Nat → Pace → State → List (Queue n) → State × Nat → Running
    behind a p old ws (new , zero)  = turn p (queued new (newest old new (paid new) ws)) (run a)
    behind a p old ws (new , suc _) = running p (queued new ws) (suc a)

  ----------------------------------------------------------------------
  -- 3. What is published

  queue-limits : Queued → Limits
  queue-limits (queued s ws) = by-queues ws (limits s)

  data Publishing : Set where
    publishing : Running → Limits → Publishing

  published : Publishing → Limits
  published (publishing _ k) = k

  its-run : Publishing → Running
  its-run (publishing r _) = r

  -- The first look is before any solve.
  begin-publishing : Pace → Hints n → (budget : Nat) → Publishing
  begin-publishing p zs b = with-limits (begin-queued zs b)
    where
    with-limits : Queued → Publishing
    with-limits w = publishing (running p w 0) (queue-limits w)

  look : Limits → Running → Publishing
  look k r@(running _ w _) = publishing r (narrower k (queue-limits w))

  -- One more part of the credit, and then a look
  publish : Nat → Publishing → Publishing
  publish a (publishing (running p w left) k) = look k (run (left + a) p w)

  publish-all : List Nat → Publishing → Publishing
  publish-all []       x = x
  publish-all (a ∷ as) x = publish-all as (publish a x)
