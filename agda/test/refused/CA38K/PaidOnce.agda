{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38K: three pairs are paid before direct counting, and its solves for the same pairs are said to cost nothing.
-- expect: UnequalTerms
-- because: 14 != 11 of type Nat
module CA38K.PaidOnce where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA35R.Controls using (in-a-ring)
open import CA38K.Controls using (with-credit)
open import CA38K.First using (after)

neighbour : with-credit in-a-ring (after 0) 100 ≡ (from-to 7 7 , 11)
neighbour = refl

refused : with-credit in-a-ring (after 3) 100 ≡ (from-to 7 7 , 11)
refused = refl
