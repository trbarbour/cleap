{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: the pair (4 , 0), claimed after the decision that x isn't four.
-- expect: UnequalTerms
-- because: !=
module CA33B.RemovedPair where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (joined-after)
open import CA32B.Dispatch using (for-x)

accepted : joined-after 9 4 4 2 5 ((for-x , true) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted
accepted = refl

refused : joined-after 9 4 4 2 5 ((for-x , true) ∷ []) ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted
refused = refl
