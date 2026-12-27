{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, refused: with the last solution the search isn't at its end.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA28L.LastIsTheEnd where

open import Kics.Base
open import Kics.Runtime using (status; exhausted)
open import CA11H.Workload using (tied; result)

-- 5 is the least fuel for all three solutions.
wrong : status (result tied 4 4 2 5) ≡ exhausted
wrong = refl
