{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H: a query that rejects its first number early can be complete below the two
-- bounds. The rule for `change` says `cut` there.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA19H.EarlyFailure where

open import Kics.Base
open import Kics.Runtime
open import CA11H.Workload using (tied; result)
open import CA19H.Early using (outcome-of)
open import CA19H.Rule

accepted : rule 2 1 2 ≡ status (result tied 4 2 1 2)
accepted = refl

wrong : rule 2 1 2 ≡ status (outcome-of 4 2 1 2)
wrong = refl
