{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38R: the cap is said to give the number when one solve is missing. There are 7 rows, and the cap is 8.
-- expect: UnequalTerms
-- because: 5 != 7 of type Nat
module CA38R.CapAlone where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA35R.Controls using (in-a-ring)
open import CA38R.Controls
open import CA38R.First

neighbour : with-credit in-a-ring at-once with-cap 11 ≡ seen (from-to 7 7) 0 11
neighbour = refl

refused : with-credit in-a-ring at-once with-cap 10 ≡ seen (from-to 7 7) 0 10
refused = refl
