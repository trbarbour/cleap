{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20A: the status of the part that was walked is not the query's. A target that no
-- payment reaches is refuted at the root, and the skipped search would have been cut.
-- expect: UnequalTerms
-- because: Kics.Runtime.exhausted != Kics.Runtime.cut
module CA20A.WalkedStatus where

open import Kics.Base
open import Kics.Runtime using (status)
open import CA11H.Workload using (tied; result)
open import CA15E.Prune using (walked)
open import CA18B.Payment using (pruned)

accepted : walked (pruned 9 4 2 99 6) ≡ status (result tied 9 4 2 6)
accepted = refl

wrong : walked (pruned 9 4 2 99 5) ≡ status (result tied 9 4 2 5)
wrong = refl
