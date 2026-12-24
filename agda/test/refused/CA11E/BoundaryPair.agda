{-# OPTIONS --safe --cubical-compatible #-}

-- At fuel n one pair more than n (n - 1) / 2 is returned: (0 , 0), which comes free with (1 , 1)'s last choice.
-- expect: UnequalTerms
-- because: 4 != 3
module CA11E.BoundaryPair where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (full; result)
open import CA10F.Exact using (size)
open import CA11E.Triangle using (lower)

accepted : size (answers (result full 3 2)) ≡ lower 2
accepted = refl

refused : size (answers (result full 3 3)) ≡ lower 3
refused = refl
