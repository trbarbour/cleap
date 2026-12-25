{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, what runs: step CA18B's pruned search of the generated payment query, with
-- the status by the rule. `k` is the solver's budget and `m` the fuel. `walking` is a
-- control. It walks the reference and then says what the rule says.
module CA19H.Direct where

open import Kics.Base
open import Kics.Runtime
open import CA11H.Workload using (tied; result)
open import CA15E.Prune using (found)
open import CA18B.Payment using (pruned)
open import CA19H.Rule

direct : (t b c k m : Nat) → Outcome (Nat × Nat)
direct t b c k m = outcome (found (pruned t b c k m)) (rule b c m)

after-walk : Status → Status → Status
after-walk exhausted s = s
after-walk cut       s = s

walking : (t b c k m : Nat) → Outcome (Nat × Nat)
walking t b c k m = outcome (found (pruned t b c k m)) (after-walk (status (result tied t b c m)) (rule b c m))
