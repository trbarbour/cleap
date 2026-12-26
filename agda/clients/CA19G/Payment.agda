{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G, CA18B's payment asked with each choice of tools: at most `b` coins of one
-- unit and `c` of two that pay `t`. The guard is the one that CA18B read, unchanged. For
-- every target, both bounds, all fuel and all budgets the outcome is the reference's.
module CA19G.Payment where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime using (ID; Outcome)
open import Kics.Types using (pairᴸ; observePair)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA18B.Syntax using (Guard)
open import CA18B.Hints using (items)
open import CA18B.Payment using (payment; ones; twos; numbers; keys-of; same-result)
open import CA19G.Tools
open import CA19G.Right

Pay : Set
Pay = Result (Nat × Nat)

-- With any tools for the numbers of this payment
asked-with : (t b c k m : Nat) (ks : List ID) → Tools (Guard.scope payment) ks → Pay
asked-with t b c k m ks T = Walk.begun T k m (Hints.itemsᵀ T (numbers t b c) (observePair (pairᴸ (ones b) (twos c))) (just t) (items (Guard.sum payment)))

-- The keys are an argument, so that they are made once.
asked : (indexed ranged : Bool) (t b c k m : Nat) → Pay
asked indexed ranged t b c k m = with-keys (keys-of b c)
  where
  with-keys : List ID → Pay
  with-keys ks = asked-with t b c k m ks (tools indexed ranged (numbers t b c) ks)

asked-right : (indexed ranged : Bool) (t b c k m : Nat) → as-outcome (asked indexed ranged t b c k m) ≡ outcome-of tied t b c m
asked-right indexed ranged t b c k m = trans
  (asked-same (tools-agree (numbers t b c) (keys-of b c) indexed ranged) (Guard.sum payment) t (pairᴸ (ones b) (twos c)) k m)
  (same-result t b c k m)
