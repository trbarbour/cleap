{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37R: with one direct solve too few, the limits are said to meet.
-- expect: UnequalTerms
-- because: 15 != 16 of type Nat
module CA37R.TooEarly where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37E.Chain using (chain)
open import CA37R.Client using (budget)
open import CA37R.Controls using (count ; between)

neighbour : between (count (chain false) (budget 100 100 26 ∷ [])) ≡ from-to 16 16
neighbour = refl

refused : between (count (chain false) (budget 100 100 25 ∷ [])) ≡ from-to 16 16
refused = refl
