{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K, what computes: CA35K's client and queue, with payments from the queue in batches. CA35K reads the limits after each payment
-- from the queue. Here the queue pays up to so many questions first, each looked at with the ledger of the moment, and then the client goes
-- on from the same place and reads the limits once.
--   Nothing of CA35K is changed. A batch is a third kind of move beside its turns.

module CA36K.Batches where

open import Kics.Base
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client
open import CA35K.Beside

module Batched {L Q R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L) where
  open Two ask bounds questions last period solve pay public

  -- What a batch leaves
  record Gathered : Set where
    constructor gathered
    field
      reached  : L
      behind   : List Q      -- still in the queue
      new      : List Q      -- paid now, the earliest first
      missed   : Nat         -- read in vain
      unused   : Nat         -- solves for which the queue had no question
  open Gathered public

  one-more : Q → Nat → Gathered → Gathered
  one-more q k (gathered t qs ns m u) = gathered t qs (q ∷ ns) (k + m) u

  mutual

    gather : Nat → L → List Q → Gathered
    gather zero    t qs = gathered t qs [] 0 0
    gather (suc a) t qs = gather-from a t (front t qs)

    gather-from : Nat → (t : L) → Front t → Gathered
    gather-from a t (none-left k)       = gathered t [] [] k (suc a)
    gather-from a t (then-pay k q qs _) = one-more q k (gather a (pay t q) qs)

  -- The limits are read only if something was paid.
  gone-on : Client → L → List Q → Client
  gone-on c t []      = c
  gone-on c t (_ ∷ _) = with-ledger t c

  joined : State → Gathered → State
  joined (state c _ ps d w l) (gathered t qs ns m u) = state (gone-on c t ns) qs (ps ++ ns) (many ns + d) (w + m) (l + u)
    where
    many : List Q → Nat
    many []       = 0
    many (_ ∷ ns) = suc (many ns)

  -- As in CA35K, nothing is read when the number is known.
  batch : Nat → State → State
  batch a s = batch-if (meets (best (client s)))
    where
    batch-if : Bool → State
    batch-if true  = state (client s) (queue s) (paid s) (drawn s) (wasted s) (returned s + a)
    batch-if false = joined s (gather a (ledger-of (client s)) (queue s))

  data Move : Set where
    turns : Turn → Move
    group : Nat → Move       -- so many solves for the queue, and one look after them

  move : Move → State → State
  move (turns w) s = turn w s
  move (group a) s = batch a s

  moves : List Move → State → State
  moves []       s = s
  moves (w ∷ ws) s = moves ws (move w s)
