{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R: `same-question` needs that one number is left. For the odd sums two are left.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA34R.NotOne where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA31D.Controls using (odd-sum)
open import CA33E.Interval
open import CA34E.Right using (numbers-of)
open import CA34R.Controls
open import CA34R.Right

accepted : four-limits (numbers-of one-in-two) ≡ from-to 1 1
accepted = fst (same-question one-in-two 1 refl)

refused : four-limits (numbers-of odd-sum) ≡ from-to 1 1
refused = fst (same-question odd-sum 1 refl)
