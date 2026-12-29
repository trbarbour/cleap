{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E: four sets with one tuple in each three of them share nothing, by their numbers. For the
-- family with 7 tuples the ten numbers leave 0 and 1.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA33E.ParityForced where

open import Kics.Base
open import CA30R.Ledger
open import CA33E.Controls
open import CA33E.Interval
open import CA33E.Tight using (counted)

accepted : highest (four-limits (counted each-three)) ≡ 0
accepted = refl

refused : highest (four-limits (proper 4 4 4 4 2 2 2 2 2 2 1 1 1 1)) ≡ 0
refused = refl
