{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32F: with the sweep three blocks with two images need two solves, and the third is given
-- back. Without it nothing is left.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA32F.WithoutSweep where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA31F.Sweep using (near-sweep ; no-sweep)
open import CA32F.Controls using (run ; two-images)

accepted : run near-sweep (3 ∷ []) two-images ≡ (from-to 4 4 , 1)
accepted = refl

refused : run no-sweep (3 ∷ []) two-images ≡ (from-to 4 4 , 1)
refused = refl
