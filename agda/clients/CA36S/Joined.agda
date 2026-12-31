{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, what computes, third part: everything that is read between solves is carried along. The parts give the limits by region, and
-- CA36H's test gives the client's own ones. That one goes on from what was still open, where CA35S reads all pairs, triples
-- and groups of four neighbours again at each look. The credit comes in parts, with a look after each.

module CA36S.Joined where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA36H.Carried using (Carried ; How ; looked ; untouched)
open import CA36H.Follow using (module Following)
open import CA36S.Client
open import CA36S.Kept

private variable
  n : Nat

module Joining (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Watching which group meet number xs ns steps period public
  private
    module H = Following which group meet number xs ns steps period

  -- The client with its parts, what is left of the credit, and what CA36H carries
  data Joined : Set where
    joined : Watched → (left : Nat) → Carried n → Joined

  begin-joined : Hints n → (budget : Nat) → Joined
  begin-joined zs b = joined (begin-watched zs b) 0 (untouched ns)

  -- A look, unless the client's own limits meet
  look-on : How → Carried n → Watched × Nat → Joined
  look-on how c (w , left) = joined w left (choose (meets (best (client (its-state w)))) c (looked ns (its-ledger (its-state w)) how c))

  -- One more part of the credit, and then a look
  grant : Nat × How → Joined → Joined
  grant (a , how) (joined w left c) = look-on how c (watch (left + a) w)

  grants : List (Nat × How) → Joined → Joined
  grants []       j = j
  grants (p ∷ ps) j = grants ps (grant p j)

  as-followed : Joined → H.Followed
  as-followed (joined w left c) = H.followed (its-state w , left) c

  joined-limits : Joined → Limits
  joined-limits (joined w left c) = by-parts (its-parts w) (H.limits-now (H.followed (its-state w , left) c))
