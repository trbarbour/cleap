{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D: CA33F's client with the certificate that asks region by region. There is one credit, one budget for probes, one ledger and one list of what
-- was paid, as in CA35S. What the client asks itself is a parameter: with no step and nothing after the steps, the regions ask everything. In the end the limits are read as in CA36D: those of the client, then the whole verdict, then the regions.

module CA37D.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits ; fresh)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Ready using (with-zeros)
open import CA32R.Combined using (many-bounds)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; worth ; module Answer ; in-round ; one-then-tail)
open import CA35D.Triples using (verdict ; closed-by)
open import CA35K.Record using (all-orders ; module Keep)
open import CA35S.Probes using (module Probing)
open import CA36D.Client using (by-region)
open import CA37D.Turns using (Policy ; opening-turns ; ask-by-region)

private variable
  n : Nat

-- What the client asks after its rounds: CA33F's tail
tail-of : ({m : Nat} → Choice m) → Family Nat n → Known n → List (Asked n)
tail-of which = one-then-tail which 0

module Regional (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Answer meet number xs ns using (learn) public
  open Keep all-orders meet number xs ns using (keep) public
  open Probing (worth ns) (λ t → many-bounds which ns (ledger t)) (in-round which 0 ns) last period learn keep (ask-by-region which policy ns) public

  -- `zs` are the pairs that are apart, and `b` is the budget for the probes of all regions together.
  opening : Hints n → Nat → State
  opening zs b = begin (opened steps (known (with-zeros zs (fresh ns)) 0 0)) opening-turns b

  its-ledger : State → Ledger n
  its-ledger s = ledger (ledger-of (client s))

  limits : State → Limits
  limits s = by (best (client s))
    where
    by : Limits → Limits
    by k = choose (meets k) k (closed-by (verdict ns (its-ledger s)) k)

  regional : State → Limits
  regional s = by-region which ns (its-ledger s) (limits s)
