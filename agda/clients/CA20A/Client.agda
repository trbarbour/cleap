{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20A, what runs: the payments of CA19G's indexed walk, without its ranges, and the
-- status by CA19H's rule. The walk also has a settled status. It is dropped before anyone
-- asks for it. The result is a data type, so whoever takes both parts makes one walk.
--
-- The rest are controls. They return the same, and do work that `fast` leaves out.
module CA20A.Client where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; status)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA19G.Tools using (Result; result)
open import CA19G.Payment using (Pay; asked)
open import CA19H.Rule using (rule)

payments : {A : Set} → Result A → List A
payments (result xs _) = xs

settled-status : {A : Set} → Result A → Status
settled-status (result _ s) = s

-- `t` is the target, `b` and `c` the most coins of one and of two, `k` the solver's budget
-- and `m` the fuel.
fast : (t b c k m : Nat) → Pay
fast t b c k m = result (payments (asked true false t b c k m)) (rule b c m)

------------------------------------------------------------------------
-- Controls: something is walked first, and then the rule answers.

after : Status → Status → Status
after exhausted s = s
after cut       s = s

-- To the end of a list of payments
ended : List (Nat × Nat) → Status
ended []       = exhausted
ended (_ ∷ xs) = ended xs

reference-first settlement-first walk-again : (t b c k m : Nat) → Pay
reference-first  t b c k m = result (payments (asked true false t b c k m)) (after (status (outcome-of tied t b c m)) (rule b c m))
settlement-first t b c k m = result (payments (asked true false t b c k m)) (after (settled-status (asked true false t b c k m)) (rule b c m))
walk-again       t b c k m = result (payments (asked true false t b c k m)) (after (ended (payments (asked true false t b c k m))) (rule b c m))
