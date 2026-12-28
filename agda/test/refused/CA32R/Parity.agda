{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R: the family with 7 tuples has the same pairs and triples as one with 8. Everything is
-- solved after ten solves, and the limits are 7 and 8. The upper one can't be 7.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA32R.Parity where

open import Kics.Base
open import CA30R.Ledger
open import CA31D.Controls using (even-sum)
open import CA32D.Many using (all-earlier)
open import CA32R.Controls

accepted : lowest (fst (Run.now-with even-sum no-zeros 10 all-earlier)) ≡ 7
accepted = refl

refused : highest (fst (Run.now-with even-sum no-zeros 10 all-earlier)) ≡ 7
refused = refl
