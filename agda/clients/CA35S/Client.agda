{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, what computes, third part: CA33F's client with CA35D's test. The client and its limits are as they were. The
-- answer to a probe is kept under all six orders of its members (CA35K), so the client's limits see it whatever order they read.

module CA35S.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (ledger ; worth ; module Answer ; bounds-of ; in-round ; one-then-tail ; module Dropping)
open import CA35D.Triples using (verdict ; closed-by)
open import CA35K.Record using (all-orders ; module Keep)
open import CA35S.Probes using (module Probing)
open import CA35S.Triples using (look-for ; start)

private variable
  n : Nat

module Closing (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Answer meet number xs ns using (learn) public
  open Keep all-orders meet number xs ns using (keep) public
  open Probing (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period learn keep (look-for ns) public
  module Original = Dropping which group meet number xs ns steps period

  -- `zs` are the pairs that are apart, and `b` is the budget for probes.
  opening : Hints n → Nat → State
  opening zs b = begin (Original.start zs) start b

  -- The client's limits, and if they don't meet, what the verdict makes of them. That is only reading.
  limits : State → Limits
  limits s = by (best (client s))
    where
    by : Limits → Limits
    by k = choose (meets k) k (closed-by (verdict ns (ledger (ledger-of (client s)))) k)

  -- With what is left of the credit
  read-out : State × Nat → Limits × Nat
  read-out (s , left) = limits s , left
