{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31J, the part that runs: several demands of units for one ticket of CA30J in a single request. The code
-- of the question is compared once, before anything else is looked at. Then each demand has its own reply,
-- with its verdict or bounds and the units that are left, and at the end there is one ticket.
module CA31J.Batch where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import CA29J.Ask
open import CA29J.Exact using (Decisive)
open import CA30J.Exact using (survives)
open import CA30J.Tied

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The demands on a saved reply, one after the other: the reply to each, and the last one saved

record Run (q : Question A) : Set where
  constructor run
  field
    replies : List (Reply A)
    last    : Saved q
open Run public

noted : {q : Question A} → Reply A → Run q → Run q
noted r (run rs s) = run (r ∷ rs) s

-- `step` says how one demand is met. Here it is CA30J's `more`.
Step : Set₁
Step = {A : Set} {q : Question A} → Nat → Saved q → Saved q

each-of : Step → {q : Question A} → List Nat → Saved q → Run q
each-of step []       s = run [] s
each-of step (k ∷ ks) s = go (step k s)
  where
  go : Saved _ → Run _
  go s = noted (now s) (each-of step ks s)

------------------------------------------------------------------------
-- 2. A step that doesn't look at the pieces where the reply is known: no unit is added, or the reply was
-- decisive before. Then the units are handed back.

decisive? : (v : Verdict) → Decisive v ⊎ ⊤
decisive? reached     = inl tt
decisive? missed      = inl tt
decisive? (between _) = inr tt

handed-back : {q : Question A} (k : Nat) (s : Saved q) → Decisive (says (now s)) → Saved q
handed-back k s d = saved (granted s + k) (reply (says (now s)) (credit (now s) + k) (state (now s))) (trans (sym (survives s d k)) (honest (more k s)))

short : Step
short zero    s = s
short (suc k) s = by (decisive? (says (now s)))
  where
  by : Decisive (says (now s)) ⊎ ⊤ → Saved _
  by (inl d) = handed-back (suc k) s d
  by (inr _) = more (suc k) s

------------------------------------------------------------------------
-- 3. At the desk

module Batches {A : Set} (means : Code → Maybe (Question A)) where
  open Desk means

  record Served : Set where
    constructor served
    field
      answers : List (Reply A)
      after   : Ticket
  open Served public

  onto : (T : Ticket) → Run (about T) → Served
  onto (ticket c q e _) (run rs s) = served rs (ticket c q e s)

  -- The code first. Another one is refused, also if there is no demand.
  batch  : Step → Code → List Nat → Ticket → Maybe Served
  batchC : Bool → Step → List Nat → Ticket → Maybe Served
  batch step c ks T = batchC (same-code (code T) c) step ks T
  batchC true  step ks T = just (onto T (each-of step ks (held T)))
  batchC false step ks T = nothing

  -- CA30J's demands one by one, each with the code
  noting : Reply A → Maybe Served → Maybe Served
  noting r nothing             = nothing
  noting r (just (served rs T)) = just (served (r ∷ rs) T)

  one-by-one : Code → List Nat → Ticket → Maybe Served
  one-by-one c []       T = just (served [] T)
  one-by-one c (k ∷ ks) T = go (resume c k T)
    where
    go : Maybe Ticket → Maybe Served
    go nothing  = nothing
    go (just T) = noting (reply-of T) (one-by-one c ks T)
