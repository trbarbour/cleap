{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: the longest open path has five questions after one decision, and four aren't enough.
-- expect: UnequalTerms
-- because: [] != (0 , 1) ∷ []
module CA33B.OneShort where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (joined-after)
open import CA32B.Dispatch using (for-x)

accepted : joined-after 9 4 4 2 5 ((for-x , true) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted
accepted = refl

refused : joined-after 9 4 4 2 4 ((for-x , true) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted
refused = refl
