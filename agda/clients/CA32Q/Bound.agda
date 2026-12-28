{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, what the client costs at most. The credit is a limit on the choices that the
-- hunt passes, for every tree and every number of probes. CA31Q's limit was the number of
-- probes times the height of the guard's tree.
--
-- The credit pays for the compared and written bits too, so these are limited with it. The
-- model's functions are counted here. Making the list of keys and the tree isn't.
module CA32Q.Bound where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA11C.Size using (+-mono)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (visits; skipped)
open import CA19F.Program using (Point)
open import CA20F.Support using (support)
open import CA20F.Use using (report-on)
open import CA31B.Visits using (settling; all-nodes; never-more)
open import CA32Q.Credit using (hunt-walks; hunt-walks-low)
open import CA32Q.Join using (start)

module _ (k m n c : Nat) (g : Assignment) (t : Nat) (P : Point) where

  private
    R = report-on k m t P

  -- The choices that the client's hunt passes
  walked : Nat
  walked = hunt-walks g n (start t P (support P)) c

  -- The report, settling and the hunt together. What isn't needed is less.
  at-most-credit : (visits R + settling (skipped R)) + walked ≤ all-nodes k m t P + c
  at-most-credit = +-mono (visits R + settling (skipped R)) (all-nodes k m t P) walked c (never-more k m t P) (hunt-walks-low g n (start t P (support P)) c)
