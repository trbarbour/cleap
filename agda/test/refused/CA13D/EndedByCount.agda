{-# OPTIONS --safe --cubical-compatible #-}

-- Both budgets pay for the only solution. Only the one that covers the two bounds lets the search end.
-- expect: UnequalTerms
-- because: cut != exhausted of type Kics.Runtime.Status
module CA13D.EndedByCount where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA11H.Workload using (tied; result)
open import CA13D.Tied using (change-interval)

accepted : result tied 4 2 1 3 ≡ outcome ((2 , 1) ∷ []) exhausted
accepted = change-interval 4 2 1 3

refused : result tied 4 2 1 2 ≡ outcome ((2 , 1) ∷ []) exhausted
refused = change-interval 4 2 1 2
