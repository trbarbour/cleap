{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R: two families of four blocks have the same number for each block, each pair and each
-- triple. One shows 7 tuples and the other one 8. All ten questions are solved, and an eleventh
-- solve is given back. The upper limit for the first family is still 8.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA31R.Decided where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA31D.Controls using (even-sum)
open import CA31R.Controls
open import CA31R.Tight using (three-first)

accepted : at-the-end three-first between-rounds (11 ∷ []) even-sum ≡ (from-to 7 8 , 1)
accepted = refl

refused : at-the-end three-first between-rounds (11 ∷ []) even-sum ≡ (from-to 7 7 , 1)
refused = refl
