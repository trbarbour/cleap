{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, at the desk that declines, for every client of Saved, all stores and all ways to write: with
-- `credit` for what was seen, all pages come, also if nobody was told that the search is over.
module CA37M.Desk where

open import Kics.Base
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans ; quotas)
open import CA20J.Checkpoint using (all-of-it)
open import CA22B.Text using (Symbol)
open import CA27Q.Shared as S using ()
open import CA32M.Moving
open import CA34M.Schedules using (replay)
open import CA35M.Exact using (stops-are)
open import CA35M.Traces using (Trace ; replay-for)
import CA35M.Right as Exact
open import CA36M.Real using (from ; needs)
open import CA37M.Fits
open import CA37M.Places
open import Saved.Opening using (Queries)

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q

  all-come : (q : Query) (start : Nat) (b : Budget) (limit : Nat) (h : Store) (rs : List Request) (earlier bs : Trace) → Seen start (earlier ++ bs) (tree q)
           → let T = length earlier in T ≤ all-of-it start (tree q) → Exact.Others Q wire notice full q start b limit T rs
           → (c : Nat) → credit start T earlier bs rs ≡ just c → c ≤ Budget.credit b
           → Exact.said Q wire notice full q start b limit T h rs ≡ Exact.in-full-from Q wire notice full q start T rs
  all-come q start b limit h rs earlier bs f v o c i p = Exact.all-come Q wire notice full q start b limit T h rs v o
      (subst (_≤ Budget.credit b) (sym as-needed) (≤-trans (needs start T rs (tree q)) c (Budget.credit b) (credit-safe start earlier bs rs c i (tree q) f) p))
    where
    T = length earlier
    as-needed : replay-for T (Exact.trace Q wire notice full q start T rs) rs ≡ needs start T rs (tree q)
    as-needed = cong (replay T) (sym (stops-are rs (quotas rs) (from start T (tree q)) (≤-refl (quotas rs))))
