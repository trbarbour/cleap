{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38R: what the client paid is said to cost direct counting nothing. So 11 solves in all would be enough, and not 21.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA38R.PaidOnce where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA35R.Controls using (in-a-ring)
open import CA38R.Controls
open import CA38R.First

neighbour : with-credit in-a-ring client-first with-cap 21 ≡ seen (from-to 7 7) 10 11
neighbour = refl

refused : with-credit in-a-ring client-first with-cap 11 ≡ seen (from-to 7 7) 10 1
refused = refl
