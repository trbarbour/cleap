{-# OPTIONS --safe --cubical-compatible #-}

-- The dearest success is paid for at 1, and the search still has failures to visit.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12B.PaidIsNotFinished where

open import Kics.Base
open import Kics.Runtime
open import CA12B.Threshold
open import CA12B.Controls using (beside; even)

accepted : (by-prices [] even ≤ 2) × Exhausted (status (search 2 [] even))
accepted = tt , tt

refused : (by-prices [] beside ≤ 1) × Exhausted (status (search 1 [] beside))
refused = tt , tt
