{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38R: one solve more is said to keep the lower limit.
-- expect: UnequalTerms
-- because: 4 != 5 of type Nat
module CA38R.MoreIsBetter where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA38R.Controls
open import CA38R.First

neighbour : with-credit worse-later at-once without 8 ≡ seen (from-to 5 7) 0 8
neighbour = refl

refused : with-credit worse-later at-once without 9 ≡ seen (from-to 5 6) 0 9
refused = refl
