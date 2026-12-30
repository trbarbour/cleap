{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H, what computes, second part: CA35S's client with CA35D's test carried along. The client, its order of asking and its budget are as
-- they were. The credit comes in parts, and after each part there may be a look. Where CA35S makes the verdict again from the
-- whole ledger to see what it makes of the limits, this only reads what was still open. As in CA35S, nothing is read once the client's own limits meet.
module CA36H.Follow where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (ledger)
open import CA35S.Client using (module Closing)
open import CA36H.Carried hiding (left)

private variable
  n : Nat

module Following (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Closing which group meet number xs ns steps period public

  record Followed : Set where
    constructor followed
    field
      reached : State × Nat         -- CA35S's state, and what is left of the credit
      carried : Carried n
  open Followed public

  known-in : State → Ledger n
  known-in s = ledger (ledger-of (client s))

  -- A look, unless the client's own limits meet
  seen : How → State × Nat → Carried n → Followed
  seen how (s , left) c = followed (s , left) (choose (meets (best (client s))) c (looked ns (known-in s) how c))

  -- One more part of the credit, and then a look
  onwards : Nat × How → Followed → Followed
  onwards (a , how) f = seen how (spend-more a (reached f)) (carried f)

  after : List (Nat × How) → Followed → Followed
  after []       f = f
  after (p ∷ ps) f = after ps (onwards p f)

  opened-with : Hints n → (budget : Nat) → Followed
  opened-with zs b = followed (opening zs b , 0) (untouched ns)

  limits-now : Followed → Limits
  limits-now f = by (best (client (fst (reached f))))
    where
    by : Limits → Limits
    by k = choose (meets k) k (closed-with (number-of (carried f)) k)
