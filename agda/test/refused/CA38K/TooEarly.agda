{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38K: with one solve too few, direct counting is said to have the number.
-- expect: UnequalTerms
-- because: 5 != 7 of type Nat
module CA38K.TooEarly where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA35R.Controls using (in-a-ring)
open import CA38K.Controls using (with-credit)
open import CA38K.First using (straight)

neighbour : with-credit in-a-ring straight 11 ≡ (from-to 7 7 , 11)
neighbour = refl

refused : with-credit in-a-ring straight 10 ≡ (from-to 7 7 , 10)
refused = refl
