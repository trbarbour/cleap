{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38D: the cap is said to settle the chain of CA37E. The sum gives 15, and 2^4 is 16.
-- expect: UnequalTerms
-- because: 15 != 16 of type Nat
module CA38D.NotSettled where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37E.Chain using (chain)
open import CA37R.Controls using (between)
open import CA38D.Client using (budget)
open import CA38D.Controls using (count ; twice-full)

neighbour : between (count twice-full (budget 9 9 0 ∷ [])) ≡ from-to 4 4
neighbour = refl

refused : between (count (chain false) (budget 100 100 0 ∷ [])) ≡ from-to 16 16
refused = refl
