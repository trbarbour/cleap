{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, what computes, second part: CA37R's caller with the cap. Before each turn the upper limit is cut to 2^j. So the cap is there before the first
-- verdict is read, before the change to direct counting, and at each later turn, also if an earlier caller has left the phase without it. If the capped
-- limits meet, the turn pays nothing.
--   What CA37R does in a turn isn't changed. Its limits never get wider, so the change to direct counting begins with the cap as well.
module CA38D.Client where

open import Kics.Base
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (Question)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA36E.Quads using (Four)
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; state ; ledger ; answers ; limits ; stand ; paid ; unless)
open import CA37R.Client public using (Budget ; budget ; for-threes ; for-fours ; for-direct ; Phase ; adding ; counting ; limits-now)
open import CA37R.Client using (module Resolve)
open import CA37R.Parts using (Count ; count ; whole ; parts)
open import CA38D.Cap

private variable
  j n : Nat

capped-state : Nat → State n → State n
capped-state j s = with-limits (capped j (limits s))
  where
  with-limits : Limits → State _
  with-limits k = state (ledger s) (answers s) k (unless (meets k) (stand s)) (paid s)

capped-count : Count j → Count j
capped-count {j} c = count (capped j (whole c)) (parts c)

capped-phase : Phase j n → Phase j n
capped-phase {j} (adding s)       = adding (capped-state j s)
capped-phase     (counting s f c) = counting s f (capped-count c)

module Capped (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  private module R = Resolve which how as ns

  turn : Budget → Phase j n → Phase j n
  turn g p = R.turn g (capped-phase p)

  turns : List Budget → Phase j n → Phase j n
  turns []       p = p
  turns (g ∷ gs) p = turns gs (turn g p)

  begin : Ledger n → Limits → List (Question n) → Phase j n
  begin t k ps = R.begin t (capped j k) ps
