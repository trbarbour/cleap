{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: two decisions about one question, where the last one is claimed to count.
-- expect: UnequalTerms
-- because: !=
module CA33B.LastCounts where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (joined-after)
open import CA32B.Dispatch using (for-x)

accepted : joined-after 9 4 4 2 6 ((for-x , true) ∷ (for-x , false) ∷ []) ≡ joined-after 9 4 4 2 6 ((for-x , true) ∷ [])
accepted = refl

refused : joined-after 9 4 4 2 6 ((for-x , true) ∷ (for-x , false) ∷ []) ≡ joined-after 9 4 4 2 6 ((for-x , false) ∷ [])
refused = refl
