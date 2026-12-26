{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L, what runs: the status of a pruned search, with one test for the whole search
-- and none for each skipped subtree. The test is whether the fuel covers all counted keys.
-- Of the skipped subtrees only one bit is read, whether there are any.
--
-- The test speaks of skipped subtrees. The part that was walked has its own status, which
-- comes first: `cut` there is `cut`, whatever the keys cost.
module CA22L.Judge where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA18B.Hints using (size)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; Priced; why)

has-fuel : Priced → Nat → Bool
has-fuel nothing   m = false
has-fuel (just js) m = at-most (size js) m

module _ {n : Nat} {A : Set} where

  -- An unknown status needs a skipped subtree.
  if-any : List (Skip n A) → Why → Verdict
  if-any []      w = it-is exhausted
  if-any (_ ∷ _) w = unknown w

  says-once : Status → Bool → List (Skip n A) → Why → Verdict
  says-once cut       _     us w = it-is cut
  says-once exhausted true  us w = it-is exhausted
  says-once exhausted false us w = if-any us w

  judge-once : Priced → Nat → Report n A → Verdict
  judge-once js m R = says-once (walked R) (has-fuel js m) (skipped R) (why js)

  -- Settled: nothing is left, or the reference searches every skipped subtree.
  settle-each : List (Skip n A) → Status
  settle-each []       = exhausted
  settle-each (u ∷ us) = both (status (search (fuel u) (decisions u) (erase (subtree u)))) (settle-each us)

  settle-once : Bool → List (Skip n A) → Status
  settle-once true  us = exhausted
  settle-once false us = settle-each us

  finish-once : Priced → Nat → Report n A → Outcome A
  finish-once js m R = outcome (found R) (both (walked R) (settle-once (has-fuel js m) (skipped R)))
