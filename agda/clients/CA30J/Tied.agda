{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30J, a stopped question that can go on only as itself. CA29J's reply has the units that are
-- left and the pieces, but not what was asked. Here the question is one value: plan, decisions, fuel,
-- target, order and requested keys. A saved reply has its question in its type, and the evidence
-- that it is the reply of one demand with all units granted so far. Where questions arrive as data,
-- a ticket keeps the code of its question, and a demand with another code is refused.
module CA30J.Tied where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions ; Status)
open import CA14C.Program using (Keys)
open import CA19B.Plan using (Plan)
open import CA28F.Inspect using (Order ; pieces)
open import CA29J.Ask
open import CA29J.Exact using (resumed)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Questions, and what a demand of k units replies

record Question (A : Set) : Set where
  constructor question
  field
    width  : Nat
    keys   : Keys width
    order  : Order
    target : Nat
    fuel   : Nat
    given  : Decisions
    plan   : Plan A
open Question public

demand : Question A → Nat → Reply A
demand q k = asked (width q) (keys q) (order q) (target q) k (fuel q) (given q) (plan q)

-- CA29J's continuation with this question's keys, order and target
onward : Question A → Nat → Reply A → Reply A
onward q k r = go-on (width q) (keys q) (order q) (target q) k r

says-of : Question A → Status
says-of q = search-says (fuel q) (given q) (plan q)

------------------------------------------------------------------------
-- 2. A saved reply of this question

record Saved (q : Question A) : Set where
  constructor saved
  field
    granted : Nat                         -- all units so far, used or not
    now     : Reply A
    honest  : now ≡ demand q granted
open Saved public

begin : (q : Question A) → Nat → Saved q
begin q k = saved k (demand q k) refl

more : {q : Question A} → Nat → Saved q → Saved q
more {q = q} k (saved j r e) =
  saved (j + k) (onward q k r) (trans (cong (onward q k) e) (resumed (width q) (keys q) (order q) (target q) j k (pieces (width q) (keys q) (fuel q) (given q) (plan q))))

parts : {q : Question A} → List Nat → Saved q → Saved q
parts []       s = s
parts (k ∷ ks) s = parts ks (more k s)

------------------------------------------------------------------------
-- 3. Questions as data. Plans have functions in them, so two of them can't be compared. Their codes
-- can, and the question is a function of its code.

Code : Set
Code = List Nat

same-code : Code → Code → Bool
same-if   : Bool → Code → Code → Bool
same-code []       []       = true
same-code (a ∷ as) (b ∷ bs) = same-if (a == b) as bs
same-code _        _        = false
same-if true  as bs = same-code as bs
same-if false _  _  = false

module Desk {A : Set} (means : Code → Maybe (Question A)) where

  record Ticket : Set where
    constructor ticket
    field
      code  : Code
      about : Question A
      coded : means code ≡ just about
      held  : Saved about
  open Ticket public

  issued : (c : Code) (m : Maybe (Question A)) → means c ≡ m → Nat → Maybe Ticket
  issued c nothing  e k = nothing
  issued c (just q) e k = just (ticket c q e (begin q k))

  issue : Code → Nat → Maybe Ticket
  issue c = issued c (means c) refl

  -- k more units for the question with the code c, from this ticket
  resume  : Code → Nat → Ticket → Maybe Ticket
  resumeC : Bool → Nat → Ticket → Maybe Ticket
  resume c k T = resumeC (same-code (code T) c) k T
  resumeC true  k (ticket c q e s) = just (ticket c q e (more k s))
  resumeC false k T                = nothing

  reply-of : Ticket → Reply A
  reply-of T = now (held T)
